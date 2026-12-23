// Computer part 1, Proposition 4.3 of the note: the defect of the path identity vanishes on every graph of a finite list, at all weights 1.
//
// List: cover T = {c, z1, z2, z3}; a vertex d with 1 to 3 neighbours among z1, z2, z3; N further vertices, each with at least
// three edges to c, z1, z2, z3, g, where g is the ghost (an edge to g is a mass); any edges inside T; masses on any of the z;
// at most 2N + 8 edges in all. One representative is taken for each class under the permutations of z1, z2, z3.
// Defect = sum over pairs of c-d paths of U(p, p') X_p X_p' + 4 (cube term) - R. All numbers are integers.
//
// Control: the same comparison with two wrong rules U. The first ignores opposite directions of a common edge (U = 1 + 1/w for each
// single edge), the second ignores opposite orders (U = U_1 U_2 for both kinds of split). Both have to fail on many graphs. The
// graphs on which the identity without the cube term fails are counted as well.
// Letters: the code writes p for pi, T for theta_f, and e for the sum E of the note (c | d | g).
// usage: path_identity Nmax
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
typedef long long ll;
typedef __int128 LL;

// ---- set partitions of the five terminals 0 = c, 1..3 = z, 4 = g ----
typedef array<int, 5> Lab;
vector<Lab> part;
map<Lab, int> idx;
const int NP = 52;
typedef array<ll, NP> Vec;                       // a table: one number per partition
vector<pair<int, int>> star_[32][NP];            // action of an outside vertex joined to a set of terminals
int join_[5][5][NP];                             // action of an edge between two terminals, -1 if it closes a cycle

Lab canon(Lab l) {
    int r[6], n = 0;
    memset(r, -1, sizeof r);
    for (int &x : l) { if (r[x] < 0) r[x] = n++; x = r[x]; }
    return l;
}
void enumerate(Lab &l, int i, int m) {
    if (i == 5) { idx[l] = part.size(); part.push_back(l); return; }
    for (int b = 0; b <= m; b++) { l[i] = b; enumerate(l, i + 1, max(m, b + 1)); }
}
Lab merged(const Lab &l, int from, int to) { Lab q = l; for (int &x : q) if (x == from) x = to; return q; }
void init() {
    Lab l{};
    enumerate(l, 0, 0);
    if (part.size() != NP) exit(2);
    for (int p = 0; p < NP; p++) {
        Lab L = part[p];
        for (int t = 0; t < 32; t++) {
            int nb = 0, W[5] = {0};
            for (int i = 0; i < 5; i++) { nb = max(nb, L[i] + 1); if (t >> i & 1) W[L[i]]++; }
            map<int, int> out;                   // choose a set S of blocks and one edge into each of them
            for (int S = 0; S < 1 << nb; S++) {
                int f = 1, first = -1;
                Lab q = L;
                for (int b = 0; b < nb; b++) if (S >> b & 1) { f *= W[b]; if (first < 0) first = b; else q = merged(q, b, first); }
                if (f) out[idx[canon(q)]] += f;
            }
            star_[t][p].assign(out.begin(), out.end());
        }
        for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) join_[i][j][p] = L[i] == L[j] ? -1 : idx[canon(merged(L, L[j], L[i]))];
    }
}
Vec add_edge(const Vec &v, int i, int j) { Vec r = v; for (int p = 0; p < NP; p++) if (v[p] && join_[i][j][p] >= 0) r[join_[i][j][p]] += v[p]; return r; }
Vec add_star(const Vec &v, int t) { Vec r{}; for (int p = 0; p < NP; p++) if (v[p]) for (auto &x : star_[t][p]) r[x.first] += v[p] * x.second; return r; }

// ---- the current graph ----
int N, type_[8], dn, inner;                       // types: bit i = joined to terminal i; dn: neighbours of d; inner: the nine edges below
const int IE[9][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {4, 1}, {4, 2}, {4, 3}};
bool adjacent(int a, int b) {                     // vertices: 0..3 cover, 4 = d, 5.. outside
    if (a > b) swap(a, b);
    if (b < 4) return a == 0 ? inner >> (b - 1) & 1 : inner >> (a + b) & 1;
    if (b == 4) return dn >> a & 1;
    return a < 4 && (type_[b - 5] >> a & 1);
}
// ---- paths from c to d, and X_p = number of forests that contain p, with no edge between the tree of p and g ----
struct Path { int v[13], n, pos[13]; ll X; };
vector<Path> paths;
int cur[13], used;
void extend(int len) {
    int v = cur[len - 1];
    if (v == 4) {
        Path p;
        p.n = len;
        fill(p.pos, p.pos + 13, -9);
        for (int i = 0; i < len; i++) { p.v[i] = cur[i]; p.pos[cur[i]] = i; }
        Lab L = {4, 1, 2, 3, 4};                  // the path and g act as one root
        for (int i = 0; i < len; i++) if (cur[i] < 4) L[cur[i]] = 4;
        Vec s{};
        s[idx[canon(L)]] = 1;
        for (int e = 0; e < 9; e++) if (inner >> e & 1) s = add_edge(s, IE[e][0], IE[e][1]);
        for (int z = 1; z < 4; z++) if (p.pos[z] < 0) {
            if (dn >> z & 1) s = add_edge(s, z, 4);
            for (int u = 0; u < N; u++) if (p.pos[5 + u] >= 0 && (type_[u] >> z & 1)) s = add_edge(s, z, 4);
        }
        for (int u = 0; u < N; u++) if (p.pos[5 + u] < 0) s = add_star(s, type_[u]);
        p.X = 0;
        for (ll x : s) p.X += x;
        paths.push_back(p);
        return;
    }
    for (int u = 0; u < 5 + N; u++) if (!(used >> u & 1) && adjacent(v, u)) { used |= 1 << u; cur[len] = u; extend(len + 1); used &= ~(1 << u); }
}
// ---- the rule U for the common edges of two paths, T = 1 + 1/w = 2 for each of them ----
struct Common { int dir, rank; };
struct Values { ll right, noDirection, noOrder; };  // the rule of the note, and the two wrong rules of the control
bool separable = true;
Values rule(const Common *b, int k) {
    if (k == 0) return {1, 1, 1};
    if (k == 1) { ll t = b->dir > 0 ? 2 : 0; return {t, 2, t}; }        // T or 2 - T
    for (int s = 1; s < k; s++) {
        int M1 = -1, m1 = 99, M2 = -1, m2 = 99;
        for (int i = 0; i < k; i++) { int r = b[i].rank; if (i < s) { M1 = max(M1, r); m1 = min(m1, r); } else { M2 = max(M2, r); m2 = min(m2, r); } }
        if (M1 > m2 && M2 > m1) continue;
        Values x = rule(b, s), y = rule(b + s, k - s);
        if (M1 < m2) return {x.right * y.right, x.noDirection * y.noDirection, x.noOrder * y.noOrder};
        return {2 - (2 - x.right) * (2 - y.right), 2 - (2 - x.noDirection) * (2 - y.noDirection), x.noOrder * y.noOrder};
    }
    separable = false;
    return {0, 0, 0};
}
Values U(const Path &a, const Path &b) {
    Common c[12];
    int k = 0;
    for (int i = 0; i + 1 < a.n; i++) {
        int x = b.pos[a.v[i]], y = b.pos[a.v[i + 1]];
        if (x >= 0 && y >= 0 && abs(x - y) == 1) c[k++] = {y - x, min(x, y)};
    }
    return rule(c, k);
}
// ---- R = A (Z - F) + B C - e F ----
ll Rvalue() {
    Vec s{};
    s[idx[Lab{0, 1, 2, 3, 4}]] = 1;
    for (int e = 0; e < 9; e++) if (inner >> e & 1) s = add_edge(s, IE[e][0], IE[e][1]);
    for (int u = 0; u < N; u++) s = add_star(s, type_[u]);
    ll A = 0, B = 0, C = 0, e = 0, F = 0;
    for (int p = 0; p < NP; p++) if (s[p]) {
        Lab l = part[p];
        int nb = 0, W[5] = {0};
        for (int i = 0; i < 5; i++) nb = max(nb, l[i] + 1);
        for (int i = 1; i < 4; i++) if (dn >> i & 1) W[l[i]]++;
        for (int S = 0; S < 1 << nb; S++) {       // d is joined to the blocks in S
            ll f = s[p];
            for (int b = 0; b < nb; b++) if (S >> b & 1) f *= W[b];
            if (!f) continue;
            bool dc = S >> l[0] & 1, dg = S >> l[4] & 1, cg = l[0] == l[4] || (dc && dg);
            (dc && cg ? F : dc ? A : cg ? B : dg ? C : e) += f;
        }
    }
    return A * (A + B + C + e) + B * C - e * F;
}
// ---- cubes: K(4,4) between {c, z1, z2, z3} and {d, three outside vertices}, minus a perfect matching without cd, minus cd ----
ll cubes() {
    ll total = 0;
    for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) for (int k = 0; k < j; k++) {
        int S[4] = {dn, type_[i], type_[j], type_[k]}, m[4] = {0, 1, 2, 3};
        ll c = 0;
        do {
            if (m[0] == 0) continue;
            bool ok = true;
            for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) if (y != m[x] && (x || y) && !(S[y] >> x & 1)) ok = false;
            c += ok;
        } while (next_permutation(m, m + 4));
        for (int u = 0; u < N; u++) if (u != i && u != j && u != k) { ll s = 1 + __builtin_popcount(type_[u]); c *= s * s; }
        total += c;
    }
    return total;
}
// ---- enumeration up to permutations of z1, z2, z3 ----
int permuted(int t, const int *p) { int r = t & ~14; for (int i = 1; i < 4; i++) if (t >> i & 1) r |= 1 << p[i]; return r; }
bool representative() {
    int p[4] = {0, 1, 2, 3};
    vector<int> me(type_, type_ + N);
    sort(me.begin(), me.end());
    me.push_back(dn);
    me.push_back(inner);
    do {
        vector<int> o;
        for (int i = 0; i < N; i++) o.push_back(permuted(type_[i], p));
        sort(o.begin(), o.end());
        o.push_back(permuted(dn, p));
        int c = 0;
        for (int e = 0; e < 9; e++) if (inner >> e & 1) {
            int a = IE[e][0], b = IE[e][1];
            c |= 1 << (e < 3 ? p[b] - 1 : e < 6 ? p[a] + p[b] : 5 + p[b]);
        }
        o.push_back(c);
        if (o < me) return false;
    } while (next_permutation(p + 1, p + 4));
    return true;
}
ll graphs, bad, noCube, noDirection, noOrder, withCube;
struct Sides { LL R, right, noDirection, noOrder, cube; };
Sides sides() {                                   // R, and the sum over pairs of paths with the three rules, cube term added
    paths.clear();
    used = 1;
    cur[0] = 0;
    extend(1);
    LL c = 4 * (LL)cubes();
    Sides s = {Rvalue(), c, c, c, c};
    for (size_t i = 0; i < paths.size(); i++) for (size_t j = 0; j <= i; j++) {
        LL x = (LL)(i == j ? 1 : 2) * paths[i].X * paths[j].X;
        Values u = U(paths[i], paths[j]);
        s.right += u.right * x;
        s.noDirection += u.noDirection * x;
        s.noOrder += u.noOrder * x;
    }
    return s;
}
void check() {
    Sides s = sides();
    graphs++;
    withCube += s.cube > 0;
    bad += s.right != s.R;
    noCube += s.right - s.cube != s.R;
    noDirection += s.noDirection != s.R;
    noOrder += s.noOrder != s.R;
}
void choose(int i, int start, int degree) {
    if (i == N) {
        for (dn = 2; dn <= 14; dn += 2) for (inner = 0; inner < 512; inner++)
            if (degree + __builtin_popcount(dn) + __builtin_popcount(inner) <= 2 * N + 8 && representative()) check();
        return;
    }
    for (int t = start; t < 32; t++) if (__builtin_popcount(t) >= 3) {
        int g = degree + __builtin_popcount(t);
        if (g + 3 * (N - i - 1) + 1 <= 2 * N + 8) { type_[i] = t; choose(i + 1, t, g); }
    }
}
int main(int argc, char **argv) {
    init();
    int top = argc > 1 ? atoi(argv[1]) : 7;
    N = 0, dn = 6, inner = 11;                    // the example of the note: the edges c z1, c z2, z1 z2, z1 d, z2 d
    Sides s = sides();
    printf("example %lld %lld %lld %lld\n", (ll)s.R, (ll)s.right, (ll)s.noDirection, (ll)s.noOrder);
    for (N = 0; N <= top; N++) {
        graphs = bad = noCube = noDirection = noOrder = withCube = 0;
        choose(0, 0, 0);
        printf("%d %lld %lld %d %lld %lld %lld %lld\n", N, graphs, bad, (int)separable, noDirection, noOrder, withCube, noCube);
        fflush(stdout);
    }
}
