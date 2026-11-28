// SPDX-License-Identifier: MIT
// Spectator Car, any season. The stock 2026 grid is database-only (db/entry26.json); this layer covers the content packages (Classic Seasons years). Adds one pickable spectator car (the F1 World driver Arron Barnes, number 99) to the entrant
// list of a season: a third car of the season's last team. The stock 2026 grid is the content package game/f1_2026 and
// every Classic Seasons year is one too, so one selector layer over the whole content.package registry reaches all of
// them, also seasons that other addons add later.
// Why a third car and not the F1 World car as a new team: the entrant parser takes the entrant's team label and looks the
// row up in entrants.teams; a team made for the car has no such row and the game crashes at boot (Sess_Parse_Entrant,
// see kizi.pps-2016). A third car of an existing team needs no new row. The driver select lists only the first two seats of
// a team, so the spectator takes the second seat and the team's own second driver becomes the third car (he still races).
#include <windows.h>

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstring>
#include <vector>

#include <string>
#include <string_view>

#include <swofty/events.hpp>
#include <swofty/mixin.hpp>
#include <swofty/systems/content.hpp>
#include <swofty/systems/drivers.hpp>

namespace swofty::game {
using Game_Place_Vehicle_t = void(void *car, const char *tag, int priority, const float *mtx_a, const float *mtx_b, float dt, uint32_t flags);
inline constexpr fn<"Game_Place_Vehicle", Game_Place_Vehicle_t> Game_Place_Vehicle{};
}

SWOFTY_SETTING(bool, classic, true);
SWOFTY_SETTING(bool, back, true);

namespace {

constexpr const char *kDriver = "game/arron_barnes";
constexpr int kNumber = 99;

}  // namespace

// ---- the spectator car starts at the back of the grid -------------------------------------------------------------------------
// When you drive the spectator car (number 99), the game puts it where qualifying or the grid draw says, sometimes inside another car or
// far off (a 23rd car, a skipped qualifying). Three seconds after the race starts it is placed one row behind the last car of the grid
// with the game's own placement request (Game_Place_Vehicle, priority 5 beats the pit lane placements) and held there while it stands
// still: it is placed again when it is more than 0.6 m off, and the hold ends for good the moment the car moves by itself (you drive).
namespace {

uintptr_t g_table = 0;
bool g_table_tried = false;
std::atomic<int> g_me{-1};          // your car, when your driver is the spectator
std::atomic<bool> g_armed{false};
double g_arm_at = 0, g_next = 0, g_give_up = 0;
bool g_placed = false, g_released = false;
float g_target[16];
float g_last[3];
bool g_have_last = false;

double now_s() { return double(GetTickCount64()) / 1000.0; }

bool rd(uintptr_t a, void *out, size_t n)
{
    SIZE_T got = 0;
    return a && ReadProcessMemory(GetCurrentProcess(), reinterpret_cast<LPCVOID>(a), out, n, &got) && got == n;
}

uint64_t vehicle(int i)
{
    uint64_t v = 0;
    return g_table && i >= 0 && i < 32 && rd(g_table + 8 * uintptr_t(i), &v, 8) ? v : 0;
}

// the vehicle's physics transform: 16 floats at [vehicle+0x558]+0x190, rows left / up / forward / position
bool matrix(uint64_t veh, float m[16])
{
    uint64_t phys = 0;
    return veh && rd(veh + 0x558, &phys, 8) && phys && rd(phys + 0x190, m, 64);
}

void reset_state()
{
    g_armed = false;
    g_placed = false;
    g_released = false;
    g_have_last = false;
}

void find_table()
{
    if (g_table || g_table_tried)
        return;
    g_table_tried = true;
    uintptr_t at = 0;
    int hits = swofty::api->scan(".xtls", "48 8D 05 ?? ?? ?? ?? 48 8B 0C F8 48 85 C9 0F 84 ?? ?? ?? ?? 4C 8B B1", &at);
    int32_t d = 0;
    if (hits >= 1 && rd(at + 3, &d, 4))
        g_table = at + 7 + intptr_t(d);
    swofty::log("[spectator-car] back of grid: vehicle table %s (matches %d)", g_table ? "found" : "NOT found", hits);
}

// the target: one row behind the last car of the grid. nullptr = ok, else the reason for the log
const char *find_target(int me, uint64_t mine)
{
    find_table();
    if (!g_table)
        return "the vehicle table was not found";
    // the safety car is the one vehicle allocated apart from the race cars (its pointer is far from the one before it)
    int sc = -1;
    uint64_t prev = 0;
    float tmp[16];
    for (int i = 0; i < 32 && sc < 0; i++) {
        uint64_t v = vehicle(i);
        if (!v)
            continue;
        uint64_t gap = prev ? (v > prev ? v - prev : prev - v) : 0;
        if (prev && gap > 0x1000000 && matrix(v, tmp))
            sc = i;
        prev = v;
    }
    struct Gc {
        int id;
        float m[16];
        float along;
    };
    std::vector<Gc> cs;
    for (int i = 0; i < 32; i++) {
        uint64_t v = vehicle(i);
        if (i == me || i == sc || !v)
            continue;
        Gc c{};
        c.id = i;
        if (!matrix(v, c.m) || std::fabs(c.m[12]) + std::fabs(c.m[13]) + std::fabs(c.m[14]) < 1.0f)
            continue;
        cs.push_back(c);
    }
    if (cs.size() < 4)
        return "fewer than 4 cars have a position yet (the grid is not formed)";
    // cars far from the middle of the field (in a garage, on a pit road) are not grid cars
    float med[3];
    for (int k = 0; k < 3; k++) {
        std::vector<float> a;
        for (const auto &c : cs)
            a.push_back(c.m[12 + k]);
        std::nth_element(a.begin(), a.begin() + a.size() / 2, a.end());
        med[k] = a[a.size() / 2];
    }
    std::vector<Gc> field;
    for (const auto &c : cs) {
        float dx = c.m[12] - med[0], dy = c.m[13] - med[1], dz = c.m[14] - med[2];
        if (dx * dx + dy * dy + dz * dz < 250.0f * 250.0f)
            field.push_back(c);
    }
    float f3[3] = {0, 0, 0};
    for (const auto &c : field)
        for (int k = 0; k < 3; k++)
            f3[k] += c.m[8 + k];
    float len = std::sqrt(f3[0] * f3[0] + f3[1] * f3[1] + f3[2] * f3[2]);
    if (field.size() < 4 || len < 0.5f)
        return "the cars do not line up on one grid";
    for (int k = 0; k < 3; k++)
        f3[k] /= len;
    Gc *rear = nullptr;
    for (auto &c : field) {
        c.along = c.m[12] * f3[0] + c.m[13] * f3[1] + c.m[14] * f3[2];
        if (!rear || c.along < rear->along)
            rear = &c;
    }
    const float gap = 9.0f;   // one grid row is about 8 m; less would touch the last car
    memcpy(g_target, rear->m, sizeof g_target);
    for (int k = 0; k < 3; k++)
        g_target[12 + k] -= rear->m[8 + k] * gap;
    float mm[16] = {};
    matrix(mine, mm);
    swofty::log("[spectator-car] back of grid: car %d from %.1f, %.1f, %.1f -> %.0f m behind car %d (last of %zu on the grid) at %.1f, %.1f, %.1f: %.1f, %.1f, %.1f",
                me, mm[12], mm[13], mm[14], gap, rear->id, field.size(), rear->m[12], rear->m[13], rear->m[14], g_target[12], g_target[13],
                g_target[14]);
    return nullptr;
}

void place(uint64_t mine)
{
    swofty::game::Game_Place_Vehicle(reinterpret_cast<void *>(mine), "kizi-spectator-car", 5, g_target, g_target, 0.0f, 0x40);
}

void frame(double, void *)
{
    if (!back.get() || !g_armed.load() || g_released || !swofty::game::Game_Place_Vehicle.address())
        return;
    int me = g_me.load();
    double t = now_s();
    if (me < 0 || t < g_arm_at || t < g_next)
        return;
    find_table();
    uint64_t mine = vehicle(me);
    if (!mine)
        return;
    if (!g_placed) {
        g_next = t + 0.5;
        if (t > g_give_up) {
            g_armed = false;
            swofty::log("[spectator-car] back of grid: gave up, the grid never formed");
            return;
        }
        if (const char *why = find_target(me, mine)) {
            static double said = 0;
            if (t - said > 5.0) {
                said = t;
                swofty::log("[spectator-car] back of grid: waiting (%s)", why);
            }
            return;
        }
        place(mine);
        g_placed = true;
        g_have_last = false;
        return;
    }
    g_next = t + 0.25;
    float m[16];
    if (!matrix(mine, m))
        return;
    if (g_have_last) {
        float dx = m[12] - g_last[0], dy = m[13] - g_last[1], dz = m[14] - g_last[2];
        if (dx * dx + dy * dy + dz * dz > 2.0f * 2.0f) {
            // it moved by itself (you drive it): let it go
            g_released = true;
            swofty::log("[spectator-car] back of grid: the car moves, hold released");
            return;
        }
    }
    float ex = m[12] - g_target[12], ey = m[13] - g_target[13], ez = m[14] - g_target[14];
    if (ex * ex + ey * ey + ez * ez > 0.6f * 0.6f) {
        place(mine);
        g_have_last = false;
        return;
    }
    g_last[0] = m[12];
    g_last[1] = m[13];
    g_last[2] = m[14];
    g_have_last = true;
}

void watch_events()
{
    for (const char *pt : {"session.start", "race.start", "session.state.enter", "session.grid", "session.formation_lap"}) {
        std::string name = pt;
        auto r = swofty::events::on(pt).after([name](std::span<const std::byte>, const swofty::events::Context &ctx) {
            if (name == "session.start")
                reset_state();
            int car = -1;
            for (const auto &e : ctx.participants())
                if (e.human && e.driver.id() == kDriver)
                    car = int(e.car);
            if (car != g_me.exchange(car))
                swofty::log("[spectator-car] back of grid: your car is %d (%s)", car, car < 0 ? "not the spectator" : "the spectator");
            if (name == "race.start" && car >= 0) {
                g_placed = false;
                g_released = false;
                g_have_last = false;
                g_arm_at = now_s() + 3.0;   // after the garage start has parked the car (2 s)
                g_give_up = g_arm_at + 60.0;
                g_armed = true;
            }
        });
        if (r != swofty::events::Result::ok)
            swofty::log("[spectator-car] event %s: %s", pt, swofty::events::name(r));
    }
    auto r = swofty::events::on_frame(frame);
    if (r != swofty::events::Result::ok)
        swofty::log("[spectator-car] frame callback %s: back of grid is off", swofty::events::name(r));
}

}  // namespace

SWOFTY_REGISTER
{
    using namespace swofty;
    // where<> sees every package, the stock game's and the ones addons add: the option decides per package in the edit.
    auto r = content::packages.layer(where<content::Package>([](const content::Package &) { return true; }),
                                     [](content::Package &p) {
        if (!classic.get())
            return;
        if (p.teams.size() == 0) {
            swofty::log("[spectator-car] %s: no teams, skipped", p.entrant_list.c_str());
            return;
        }
        // Already has the spectator (another addon, e.g. kizi.pps-2016, or this layer applied twice): leave it.
        for (const auto &t : p.teams)
            for (const auto &s : t.drivers)
                if (s.driver.id() == kDriver) {
                    swofty::log("[spectator-car] %s: already has the spectator driver, skipped", p.entrant_list.c_str());
                    return;
                }
        content::Team &t = *(p.teams.end() - 1);   // the season's last team
        content::Seat s;
        s.driver = Ref<drivers::Identity>(kDriver);
        // 0.2.2: 99 unless a driver of the season already has it (Giovinazzi, Alfa Romeo 2019-2021): then the first free number below
        int number = kNumber;
        for (int tries = 0; tries < 60; tries++) {
            bool used = false;
            for (const auto &tm : p.teams)
                for (const auto &d : tm.drivers)
                    used |= d.number == number;
            if (!used)
                break;
            number--;
        }
        if (number != kNumber)
            swofty::log("[spectator-car] %s (season %d): number %d is taken by another driver, the spectator car gets %d", p.entrant_list.c_str(), p.season,
                        kNumber, number);
        s.number = number;
        // The seat needs a look or the driver has no head and body (loading hangs). The package's seats carry none (the core
        // takes it from the season's team/driver table), so use the label Classic Seasons gives the driver the seat displaces:
        // <year>-cs_<team>_<driver>. A seat that does carry a look keeps it.
        const content::Seat *from = t.drivers.size() > 1 ? &t.drivers[1] : (t.drivers.empty() ? nullptr : &t.drivers[0]);
        if (from) {
            s.look = from->look;
            if (s.look.empty()) {
                std::string orig(from->driver.id());
                auto slash = orig.rfind('/');
                if (slash != std::string::npos)
                    orig = orig.substr(slash + 1);
                s.look = Ref<drivers::Look>("game/" + std::to_string(p.season) + "-cs_" + t.key + "_" + orig);
            }
        }
        t.drivers.insert(t.drivers.begin() + (t.drivers.empty() ? 0 : 1), s);
        swofty::log("[spectator-car] %s (season %d): spectator car (number %d) added as seat 2 of team '%s', %zu cars in the team now",
                    p.entrant_list.c_str(), p.season, number, t.key.c_str(), t.drivers.size());
    });
    swofty::log("[spectator-car] layer on every content package submitted (result %d)", int(r.result()));
}

SWOFTY_ON_LOAD
{
    swofty::log("[spectator-car] loaded: classic years %s, back of grid %s", classic.get() ? "on" : "off", back.get() ? "on" : "off");
    watch_events();
}

SWOFTY_ADDON()
