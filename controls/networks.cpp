#include <algorithm>
#include <array>
#include <cassert>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

// Independent horizontal sweep of all axis-parallel square dissections.
// A live square is an edge between the horizontal levels at its top and bottom.
// Closing a contiguous interval of live squares creates a new level. Kirchhoff
// width conservation and unit conductances determine every level exactly.

using i64 = long long;
using i128 = __int128_t;
static_assert(LDBL_MANT_DIG >= 64, "certified residual needs extended long double");

struct Edge { int top, bottom; bool boundary; };
struct Event { int first, last, new_first, count; };
struct Square { i64 x, y, side; };

int max_n = 13, max_b = 19;
std::vector<Edge> edges;
std::vector<Event> events;
std::vector<int> active;
std::set<std::string> output;
uint64_t states = 0, leaves = 0, numeric_pass = 0, exact_pass = 0;
uint64_t conductance_prunes = 0;
bool prune_conductance = false;
std::array<uint64_t, 8> rejection{};
std::array<uint64_t, 20> by_n{};
std::chrono::steady_clock::time_point start_time;

static i64 determinant(std::vector<std::vector<i64>> a) {
    const int n = (int)a.size();
    if (n == 0) return 1;
    i64 prev = 1, sign = 1;
    for (int k = 0; k < n - 1; ++k) {
        if (a[k][k] == 0) {
            int pivot = k + 1;
            while (pivot < n && a[pivot][k] == 0) ++pivot;
            if (pivot == n) return 0;
            std::swap(a[k], a[pivot]);
            sign = -sign;
        }
        i64 p = a[k][k];
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                i128 numerator = (i128)a[i][j] * p - (i128)a[i][k] * a[k][j];
                assert(numerator % prev == 0);
                i128 val = numerator / prev;
                assert(val >= INT64_MIN && val <= INT64_MAX);
                a[i][j] = (i64)val;
            }
            a[i][k] = 0;
        }
        prev = p;
    }
    return sign * a[n-1][n-1];
}

static bool solve_numeric(const std::vector<std::vector<i64>>& aa,
                          const std::vector<i64>& bb,
                          const std::vector<int>& actual_bottom,
                          long double& error_bound,
                          std::vector<double>& volts) {
    const int m = (int)aa.size();
    error_bound = std::numeric_limits<long double>::infinity();
    double a[20][21] = {};
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) a[i][j] = (double)aa[i][j];
        a[i][m] = (double)bb[i];
    }
    for (int k = 0; k < m; ++k) {
        int p = k;
        for (int i = k+1; i < m; ++i) if (std::abs(a[i][k]) > std::abs(a[p][k])) p = i;
        if (std::abs(a[p][k]) < 1e-12) return true; // uncertain: use exact solver
        if (p != k) for (int j = k; j <= m; ++j) std::swap(a[k][j], a[p][j]);
        for (int i = k+1; i < m; ++i) {
            double ratio = a[i][k] / a[k][k];
            for (int j = k+1; j <= m; ++j) a[i][j] -= ratio * a[k][j];
            a[i][k] = 0;
        }
    }
    volts.assign(m+2, 0.0);
    volts[0] = 1;
    for (int i = m-1; i >= 0; --i) {
        double r = a[i][m];
        for (int j = i+1; j < m; ++j) r -= a[i][j] * volts[j+1];
        volts[i+1] = r / a[i][i];
    }
    // Certified rejection bound. For this connected graph, the diagonal of the
    // grounded Laplacian inverse is an effective resistance to {top,bottom},
    // at most n edges. Cauchy-Schwarz bounds each inverse entry by n, hence
    // ||A^-1||_inf <= m*n. A solution residual therefore bounds voltage error.
    // The long-double residual has a conservative 1e-12 rounding cushion.
    // The Dirichlet determinant counts two-root spanning forests, so D<=2^n;
    // every strictly positive exact voltage difference is at least 1/2^n.
    long double max_residual = 0;
    for (int i = 1; i <= m; ++i)
        if (std::abs(volts[i]) > 2) return true; // uncertain: exact solver
    for (int i = 0; i < m; ++i) {
        long double residual = (long double)bb[i];
        for (int j = 0; j < m; ++j)
            residual -= (long double)aa[i][j] * (long double)volts[j+1];
        max_residual = std::max(max_residual,std::abs(residual));
    }
    error_bound = (long double)m * edges.size() * (max_residual + 1e-12L);
    long double min_positive = 1.0L / (1ULL << edges.size());
    if (error_bound >= min_positive/4) return true; // uncertain: exact solver
    for (int i = 2; i <= m; ++i)
        if ((long double)volts[i] - volts[i-1] > 2*error_bound) return false;
    for (int i = 0; i < (int)edges.size(); ++i) {
        long double gap = (long double)volts[edges[i].top] - volts[actual_bottom[i]];
        if (gap + 2*error_bound < min_positive) return false;
    }
    return true;
}

static std::array<i64,3> transformed(Square z, i64 q, int orient) {
    i64 x = z.x, y = z.y, s = z.side;
    if (orient >= 4) x = q-x-s;
    switch (orient % 4) {
        case 0: return {x,y,s};
        case 1: return {q-y-s,x,s};
        case 2: return {q-x-s,q-y-s,s};
        default: return {y,q-x-s,s};
    }
}

static void accept_leaf(int closed_interior, int top_count) {
    prune_conductance = false;
    ++leaves;
    const int n = (int)edges.size();
    const int bcost = n + closed_interior;
    if (bcost > max_b) return;
    const int m = (int)events.size();
    const int bottom = m+1;
    std::vector<int> actual_bottom(n);
    for (int i = 0; i < n; ++i) actual_bottom[i] = edges[i].bottom;
    for (int id : active) actual_bottom[id] = bottom;

    std::vector<std::vector<i64>> aa(m, std::vector<i64>(m,0));
    std::vector<i64> bb(m,0);
    for (int i = 0; i < n; ++i) {
        int u = edges[i].top, v = actual_bottom[i];
        if (u == v) return;
        if (u > 0 && u < bottom) {
            aa[u-1][u-1]++;
            if (v > 0 && v < bottom) aa[u-1][v-1]--;
            if (v == 0) bb[u-1]++;
        }
        if (v > 0 && v < bottom) {
            aa[v-1][v-1]++;
            if (u > 0 && u < bottom) aa[v-1][u-1]--;
            if (u == 0) bb[v-1]++;
        }
    }
    std::vector<double> dv;
    long double voltage_error;
    bool ordered = solve_numeric(aa,bb,actual_bottom,voltage_error,dv);
    if (dv.size() == (size_t)(m+2) && std::isfinite(voltage_error)) {
        long double current = 0;
        for (int i = 0; i < top_count; ++i)
            current += (long double)dv[0] - dv[actual_bottom[i]];
        if (current + top_count*voltage_error + 1e-12L < 1) {
            prune_conductance = true;
            ++conductance_prunes;
        }
    }
    if (!ordered) return;
    ++numeric_pass;

    i64 d = determinant(aa);
    if (d <= 0) { rejection[0]++; return; }
    std::vector<i64> num(m+2,0);
    num[0] = d;
    for (int j = 0; j < m; ++j) {
        auto ac = aa;
        for (int i = 0; i < m; ++i) ac[i][j] = bb[i];
        num[j+1] = determinant(ac);
    }
    i64 g = d;
    for (i64 x : num) g = std::gcd(g,std::llabs(x));
    i64 q = d/g;
    for (i64& x : num) x /= g;
    for (int i = 1; i <= m; ++i) {
        if (num[i] <= 0 || num[i] >= q) { rejection[1]++; return; }
        if (i > 1 && num[i] > num[i-1]) { rejection[2]++; return; }
    }
    for (int i = 0; i < n; ++i) if (num[edges[i].top] <= num[actual_bottom[i]]) { rejection[3]++; return; }

    std::vector<Square> sq(n);
    std::vector<int> row;
    i64 cursor = 0;
    for (int i = 0; i < top_count; ++i) {
        row.push_back(i);
        sq[i].x = cursor;
        sq[i].side = num[edges[i].top] - num[actual_bottom[i]];
        sq[i].y = num[actual_bottom[i]];
        cursor += sq[i].side;
    }
    if (cursor != q) { rejection[4]++; return; }
    for (const Event& ev : events) {
        if (ev.last >= (int)row.size()) return;
        i64 x = sq[row[ev.first]].x;
        i64 oldsum = 0;
        for (int j = ev.first; j <= ev.last; ++j) oldsum += sq[row[j]].side;
        std::vector<int> newrow;
        for (int j = 0; j < ev.count; ++j) {
            int id = ev.new_first+j;
            sq[id].x = x;
            sq[id].side = num[edges[id].top] - num[actual_bottom[id]];
            sq[id].y = num[actual_bottom[id]];
            x += sq[id].side;
            newrow.push_back(id);
        }
        if (x != sq[row[ev.first]].x+oldsum) { rejection[4]++; return; }
        row.erase(row.begin()+ev.first,row.begin()+ev.last+1);
        row.insert(row.begin()+ev.first,newrow.begin(),newrow.end());
    }
    i128 area = 0;
    int observed_cost = 0;
    for (auto z : sq) {
        if (z.x < 0 || z.y < 0 || z.side <= 0 || z.x+z.side > q || z.y+z.side > q) { rejection[5]++; return; }
        area += (i128)z.side*z.side;
        bool border = (z.x == 0 || z.y == 0 || z.x+z.side == q || z.y+z.side == q);
        observed_cost += border ? 1 : 2;
    }
    if (area != (i128)q*q || observed_cost != bcost) { rejection[6]++; return; }
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
        i64 overlap_x = std::min(sq[i].x+sq[i].side,sq[j].x+sq[j].side)-std::max(sq[i].x,sq[j].x);
        i64 overlap_y = std::min(sq[i].y+sq[i].side,sq[j].y+sq[j].side)-std::max(sq[i].y,sq[j].y);
        if (overlap_x > 0 && overlap_y > 0) { rejection[7]++; return; }
    }
    ++exact_pass;
    ++by_n[n];
    for (int orient = 0; orient < 8; ++orient) {
        std::vector<std::array<i64,3>> triples;
        for (auto z : sq) triples.push_back(transformed(z,q,orient));
        std::sort(triples.begin(),triples.end());
        std::ostringstream line;
        line << bcost << ' ' << n << ' ' << q;
        for (auto t : triples) line << ' ' << t[0] << ' ' << t[1] << ' ' << t[2];
        output.insert(line.str());
    }
}

static void dfs(int top_count, int closed_interior, int mirror_cmp) {
    ++states;
    const int used = (int)edges.size();
    accept_leaf(closed_interior,top_count);
    if (prune_conductance) return;
    if (used >= max_n || used+closed_interior >= max_b) return;
    const int a = (int)active.size();
    if (a <= 1) return; // A single live square spans the full width and reaches the bottom.
    for (int l = 0; l < a; ++l) for (int r = l; r < a; ++r) {
        // Keep the lexicographically smaller event history under horizontal
        // reflection. Reflection preserves event times and maps [l,r] to
        // [a-1-r,a-1-l]. The output emits both orientations anyway.
        int next_mirror_cmp = mirror_cmp;
        if (mirror_cmp == 0) {
            int ml = a-1-r, mr = a-1-l;
            if (l > ml || (l == ml && r > mr)) continue;
            if (l < ml || (l == ml && r < mr)) next_mirror_cmp = -1;
        }
        int next_interior = closed_interior;
        for (int j = l; j <= r; ++j) if (!edges[active[j]].boundary) ++next_interior;
        if (next_interior > max_b-1 || used+next_interior >= max_b) continue;
        const int node = (int)events.size()+1;
        std::vector<int> closing(active.begin()+l,active.begin()+r+1);
        for (int id : closing) edges[id].bottom = node;
        const int max_k = std::min(max_n-used,max_b-used-next_interior);
        for (int k = 1; k <= max_k; ++k) {
            int new_first = (int)edges.size();
            std::vector<int> nextactive = active;
            nextactive.erase(nextactive.begin()+l,nextactive.begin()+r+1);
            for (int j = 0; j < k; ++j) {
                bool boundary = (l == 0 && j == 0) || (r == a-1 && j == k-1);
                edges.push_back({node,-1,boundary});
                nextactive.insert(nextactive.begin()+l+j,new_first+j);
            }
            if (nextactive.size() > 1) {
                events.push_back({l,r,new_first,k});
                auto oldactive = std::move(active);
                active = std::move(nextactive);
                dfs(top_count,next_interior,next_mirror_cmp);
                active = std::move(oldactive);
                events.pop_back();
            }
            edges.resize(new_first);
        }
        for (int id : closing) edges[id].bottom = -1;
    }
}

static bool save_output(const char* path) {
    std::ofstream out(path);
    if (!out) return false;
    for (const auto& line : output) out << line << '\n';
    return (bool)out;
}

int main(int argc,char** argv) {
    if (argc < 4) {
        std::cerr << "usage: sweep MAX_N MAX_B OUTPUT_PATH\n";
        return 2;
    }
    max_n = std::atoi(argv[1]); max_b = std::atoi(argv[2]);
    if (max_n < 1 || max_n > 19 || max_b < 1) return 2;
    start_time = std::chrono::steady_clock::now();
    // Every nontrivial tiling has four distinct corner squares. With b border
    // squares, the sum of square counts on the four sides is b+4 <= n+4.
    // Rotate a least-populated side to the top; all eight orientations are
    // emitted at each leaf, so this loses no oriented layout.
    int top_limit = std::min(max_n,(max_n+4)/4);
    for (int k = 1; k <= top_limit; ++k) {
        edges.clear(); active.clear(); events.clear();
        for (int j = 0; j < k; ++j) { edges.push_back({0,-1,true}); active.push_back(j); }
        dfs(k,0,0);
        auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start_time).count();
        std::cerr << "top=" << k << " states=" << states << " leaves=" << leaves
                  << " numeric=" << numeric_pass << " exact=" << exact_pass
                  << " unique=" << output.size() << " seconds=" << seconds << "\n";
        if (!save_output(argv[3])) { std::cerr << "cannot write output\n"; return 2; }
    }
    std::cerr << "by_n:";
    for (int n = 1; n <= max_n; ++n) std::cerr << ' ' << n << ':' << by_n[n];
    std::cerr << '\n';
    std::cerr << "rejection:";
    for (auto z : rejection) std::cerr << ' ' << z;
    std::cerr << '\n';
    std::cerr << "conductance_prunes=" << conductance_prunes << '\n';
}
