---
title: "A uniform constant 76/75 for edge correlations in weighted random spanning forests"
author: "Ignacio Bolívar Centeno"
date: "Version 1, 2026-12-17"
---

**Abstract.** Let $F$ be a random spanning forest of a finite graph with nonnegative edge weights, chosen with probability proportional to the product of its edge weights. We prove that $\Pr(e,f\in F)\le\frac{76}{75}\Pr(e\in F)\Pr(f\in F)$ for any two distinct edges $e,f$. The previous best constant was $1.018781$; the conjectured constant is $1$. The proof applies results of Kortchemski et al. (matrix stability, three-point and pairing inequalities) at two new matrix shifts and reduces the remaining cases to a finite certificate, checked in exact rational arithmetic. The theorem is also proved in Lean 4.

# 1. Result and history

Let $G$ be a finite multigraph (loops allowed) with a weight $w_g\ge0$ on each edge $g$. A spanning forest is an acyclic edge set; $F$ is chosen with probability $w^F/Z_G$, where $w^F=\prod_{g\in F}w_g$ and $Z_G=\sum_F w^F$. The weighted form of the Kahn-Grimmett-Winkler conjecture asks whether $\Pr(e,f\in F)\le\Pr(e\in F)\Pr(f\in F)$ for all distinct edges $e,f$ (Grimmett and Winkler [GW, Conjecture 1.1] for unit weights, Kahn and Neiman [KN, Conjecture 10] for general weights; both as cited in [K]). It is open.

**Theorem.** For every finite multigraph $G$ with nonnegative edge weights and all distinct edges $e,f$,
$$\Pr(e,f\in F)\le\tfrac{76}{75}\,\Pr(e\in F)\,\Pr(f\in F).$$

Uniform constants $C$ with $\Pr(e,f\in F)\le C\Pr(e\in F)\Pr(f\in F)$ for all graphs and weights:

| $C$ | source | date | status |
|--------------|---------------------------------|---------|----------------|
| $2$ | Brändén and Huh, Lorentzian polynomials [BH] | 2020 | refereed |
| $4/3$ | Leake and Li [LL] (positive weights) | 2026-11-03 | arXiv preprint, v1 |
| $9/8$ | Basdekis [Ba] | 2026-12-11 | Figshare preprint, v1 |
| $1.6952$ | Purbhoo [Pu, Theorem 1.3] | 2026-12-13 | arXiv preprint, v1 |
| $1.018781$ | Kortchemski et al. [K, Theorem 1.2], $C_*=1.0187805\ldots$ | 2026-12-14 | Hexagon preprint, v1 |
| $76/75=1.01333\ldots$ | this note | 2026-12-17 | version 1 |

For the preprints, the date is that of version 1, the only version when we last checked (2026-12-17).

# 2. What is taken from Kortchemski et al.

We use four results of [K]: "Connectivity inequalities and approximate negative correlation in random spanning forests", by Astra, Claude and Carbon, directed by Igor Kortchemski, Hexagon preprint hexagon:2612.02026, version 1, 2026-12-14. It is a preprint and has not been refereed. The authors give a Lean 4 formalisation of their five theorems [KL]. The Lean proof of our Theorem (Section 10) is built on it, so the parts of it that we use are compiled and checked there. We read the proofs of Lemmas 2.1 and 2.2, Proposition 2.3 and Corollary 2.4 and found them sound, and we checked the identity of Lemma 2.1 in exact arithmetic on small random multigraphs. All results below are stated in [K] for finite loopless multigraphs with nonnegative weights.

* **[K, Corollary 2.4] (matrix stability).** For a graph $H$ and a complex symmetric matrix $A$ indexed by $V(H)$ let $R_H(A)=\sum_{F}w^F\det(I+U_F^{T}AU_F)$, where the columns of $U_F$ are the indicator vectors of the vertex sets of the trees of $F$. For every real symmetric $A$ and real vectors $h,k$, write $R_H(A+s\,hh^T+t\,kk^T)=c_{00}+c_{10}s+c_{01}t+c_{11}st$ (it is affine in $s$ and in $t$). Then $c_{10}c_{01}\ge c_{00}c_{11}$. We call $c_{10}c_{01}-c_{00}c_{11}$ the *Rayleigh difference*.
* **[K, Theorem 1.3] (three-point inequality).** For distinct vertices $a,b,c$, let $D,X_{ab},X_{ac},X_{bc},T$ be the total weights of the forests inducing on $\{a,b,c\}$ the partitions $a|b|c$, $ab|c$, $ac|b$, $bc|a$, $abc$. Then $DT\ge X_{ab}X_{ac}+X_{ab}X_{bc}+X_{ac}X_{bc}$. Basdekis [Ba] proved this inequality for every finite graph independently and three days earlier; we cite [K] because its Lean version is the one used in Section 10.
* **[K, Theorem 3.1, inequality (3.2)] (pairing inequality).** For four distinct terminals $a,b,c,d$ (all other vertices non-terminal): $D\,W_{ab|cd}\le W_{ab}W_{cd}$, where $D$ is the weight of the partition of the terminals into singletons and $W_{ab}$ that of the partition whose only non-singleton block is $\{a,b\}$.
* **[K, Proposition 4.1].** In the notation of Section 3 below, $1-\frac{AB}{nu}\le\frac{u-1}{4u(u^2+u+1)}$.

We also use the case of edges with a common vertex, where the constant is $1$. Schubr [S] attributes it, for every graph and all weights, to Chen, Zhan, Wang and Tang [CZWT]; proofs are also in [K, proof of Theorem 1.2] (from Corollary 2.4) and [Pu, Theorem 1.2]. The reduction in Section 3 follows [K, Section 4]; the shifts of Sections 5 and 6, the compactification of Section 8 and the certificate of Section 9 are, as far as we know, new.

# 3. Reduction

If $e$ or $f$ is a loop or has weight $0$, or $e,f$ are parallel, then $\Pr(e,f\in F)=0$. If $e,f$ share exactly one vertex, the inequality holds with constant $1$ (Section 2). So let $e=01$ and $f=23$ have four distinct endpoints and weights $\omega_e,\omega_f>0$. Let $H$ be $G$ with $e$, $f$ and all loops deleted; it is loopless, and no probability changes. A forest of $G$ is a forest $F'$ of $H$ plus a subset of $\{e,f\}$, and which subsets may be added depends only on the partition $\pi$ that $F'$ induces on the terminals $\{0,1,2,3\}$. Let $W_\pi$ be the total weight of the forests of $H$ inducing $\pi$, divided by the weight $D\ge1$ of the partition into singletons (the empty forest has weight $1$). Let $n=\sum_\pi W_\pi$, let $A$ (resp. $B$) be the sum of $W_\pi$ over the $\pi$ that separate $0,1$ (resp. $2,3$), and $u$ the sum over the $\pi$ to which both $e$ and $f$ can be added. Then $Z_G/D=n+A\omega_e+B\omega_f+u\omega_e\omega_f$, and, exactly as in [K, (4.3)],
$$\frac{\Pr(e,f\in F)}{\Pr(e\in F)\Pr(f\in F)}=1+\frac{nu-AB}{(A+u\omega_f)(B+u\omega_e)}\le\max(1,\rho),\qquad\rho:=\frac{nu}{AB},$$
because $(A+u\omega_f)(B+u\omega_e)\ge AB>0$. **It suffices to prove $\rho\le R:=76/75$.**

*Notation.* $z=W_{01|2|3}$, $d=W_{23|0|1}$. For a cross pair $\{p,q\}$ ($p\in\{0,1\}$, $q\in\{2,3\}$), $c_{pq}$ is the weight of the partition whose only non-singleton block is $\{p,q\}$; $r_0=c_{02}+c_{03}$, $r_1=c_{12}+c_{13}$, $s_0=c_{02}+c_{12}$, $s_1=c_{03}+c_{13}$. Further $W_5=W_{01|23}$, $X=W_{02|13}$, $Y=W_{03|12}$. Both edges can be added exactly to the partition into singletons and to the four partitions with one cross pair, so $u=1+r_0+r_1=1+s_0+s_1\ge1$ [K, Lemma 4.2].

# 4. Three scalar inputs

**(1) Lower bounds for $A$ and $B$.** Identify $2$ and $3$ in $H$ to a vertex $\partial$ and discard loops. Forests of the quotient correspond bijectively, with the same weights, to the forests of $H$ separating $2$ and $3$, so the normalised total weight of the quotient is $B$. On the terminals $0,1,\partial$ the normalised weights are $1$ ($0|1|\partial$), $z$ ($01|\partial$), $r_0$ ($0\partial|1$), $r_1$ ($1\partial|0$) and $B-1-z-r_0-r_1$ ($01\partial$). The three-point inequality gives $B-1-z-r_0-r_1\ge z(r_0+r_1)+r_0r_1$, that is (this is [K, Lemma 4.2]),
$$B\ge uz+(1+r_0)(1+r_1),\qquad\text{and symmetrically}\qquad A\ge ud+(1+s_0)(1+s_1).\tag{1}$$

**(P) Pairing.** The pairing inequality with terminals $0,1,2,3$, divided by $D^2$, reads $W_5\le zd$.

**(S) Stability on the terminals.** Let $A$ be supported on the terminal rows and columns, with $4\times4$ block $S$. In $\det(I+U_F^TAU_F)$ a tree containing no terminal contributes an identity row and column, so $R_H(A)/D=\mathcal R(S):=\sum_\pi W_\pi\det(I+B_\pi^TSB_\pi)$, where $B_\pi$ is the $4\times|\pi|$ indicator matrix of the blocks of $\pi$. By [K, Corollary 2.4], for every real symmetric $4\times4$ matrix $S$, the coefficients of $\mathcal R(S+s\,hh^T+t\,kk^T)$ with $h=e_0-e_1$, $k=e_2-e_3$ have nonnegative Rayleigh difference. In $\det(I+B_\pi^TSB_\pi)$ the entry at blocks $C,C'$ is $[C=C']+\sum_{x\in C,\,y\in C'}S_{xy}$.

# 5. First shift: inequality (3)

Let $x,y$ be real with $L:=x+y-2>0$, let $m\ge0$, $V=(-x,-y,1,1)^T$ and
$$S=\operatorname{diag}(-x,-y,0,0)+\tfrac{m}{1+mL}\,VV^T.$$
Each coefficient of $\mathcal R(S+s\,hh^T+t\,kk^T)$ is affine in $\tau=m/(1+mL)$ (a rank-one perturbation); multiply all four by $1+mL>0$. With $J=xy$ and $\Phi=(u+1)J-(u-r_0)x-(1+r_0)y-z(L+2)$, expansion of the fifteen determinants gives
$$\begin{aligned}
(1+mL)c_{00}&=AJ-n(L+1+mL)+m(BL-\Phi),\\
(1+mL)c_{10}&=-AL+m[4d+(u+1)L+u+3],\\
(1+mL)c_{01}&=-BL+(1-2m)\Phi+m(u-1)J,\\
(1+mL)c_{11}&=-(u+1)L+u-1+m[(u+3)L+8].
\end{aligned}\tag{2}$$
These are polynomial identities in the fifteen weights, after eliminating $W_{013|2}=B-u-z-W_{012|3}-X-Y$, $W_{123|0}=A-u-d-W_{023|1}-X-Y$, $c_{03}=r_0-c_{02}$, $c_{13}=u-1-r_0-c_{12}$ and $W_{0123}=n-\sum_{\pi\ne0123}W_\pi$; all other weights cancel. They are verified symbolically by `identities.py`.

Now put $x=\alpha(L+2)$, $y=(1-\alpha)(L+2)$ with $\alpha$ real and fixed. Then $(1+mL)^2(c_{10}c_{01}-c_{00}c_{11})$ is a polynomial in $L$ of degree two (the terms in $L^3$ cancel), and it is $\ge0$ for all $L>0$. Dividing by $L^2$ and letting $L\to\infty$, its $L^2$ coefficient is $\ge0$. That coefficient is the difference of the two sides of
$$n(1+m)\Delta\le B[A-m^2(u+3)]+Q\,[z+(u-r_0)\alpha+(1+r_0)(1-\alpha)]+P_0\,\alpha(1-\alpha),\tag{3}$$
where $\Delta=u+1-m(u+3)$, $Q=(1-2m)A+m^2(u-1)$ and $P_0=(1-u-8m)A+4dm\Delta+2m(u+1)^2-m^2(u-1)^2$. So (3) holds for every real $\alpha$ and every $m\ge0$. The symmetry $0\leftrightarrow2$, $1\leftrightarrow3$ exchanges $A\leftrightarrow B$, $z\leftrightarrow d$, $r_i\leftrightarrow s_i$ and gives the *swapped* (3).

# 6. Second shift: inequality (4)

Take $S=-\mathbf 1\mathbf 1^T/v$ with $0<v\le2$ and multiply the four coefficients by $v$. Expansion gives
$$\begin{aligned}
vc_{00}&=(v-16)n+6(A+B)+4(d+z)+8W_5-4(X+Y)+2-2u,\\
vc_{10}&=(2v-16)A+4d+5u+3,\qquad vc_{01}=(2v-16)B+4z+5u+3,\\
vc_{11}&=V':=(3u+1)v-16u.
\end{aligned}$$
Here $V'\le2(3u+1)-16u<0$, and $vc_{10}$, $vc_{01}$, $V'$ do not involve $W_5,X,Y$. The Rayleigh difference is $v^{-2}(vc_{10}\cdot vc_{01}-vc_{00}\cdot V')$ and increases with $vc_{00}$; replacing $W_5$ by $zd\ge W_5$ (P) and $X,Y\ge0$ by $0$ increases $vc_{00}$. Hence
$$[(2v-16)A+4d+5u+3]\,[(2v-16)B+4z+5u+3]-\bar g\,V'\ge0,\tag{4}$$
where $\bar g=(v-16)n+6(A+B)+4(d+z)+8zd+2-2u$.

# 7. Large $u$

By [K, Proposition 4.1], $\rho-1\le\rho\,\phi(u)$ with $\phi(u)=\frac{u-1}{4u(u^2+u+1)}$. On $[3,\infty)$, $\phi$ is decreasing (the numerator of $\frac{d}{du}\frac{u-1}{u^3+u^2+u}$ is $-2u^3+2u^2+2u+1<0$) and $\phi(3)=1/78$, so $\rho\le78/77<76/75$ (as $78\cdot75<76\cdot77$).

# 8. Bounded $u$: reduction to a finite certificate

Let $1\le u\le3$. Define $i=(r_0-r_1)^2/(u-1)^2$ and $j=(s_0-s_1)^2/(u-1)^2$ (both $0$ if $u=1$); they lie in $[0,1]$ since $|r_0-r_1|\le r_0+r_1=u-1$. Put $P_i=(u+1)^2-i(u-1)^2=4(1+r_0)(1+r_1)$ and $P_j=(u+1)^2-j(u-1)^2=4(1+s_0)(1+s_1)$, and
$$a=\frac{P_j}{4A},\quad b=\frac{P_i}{4B},\quad\xi=\frac1A=\frac{4a}{P_j},\quad\zeta=\frac1B=\frac{4b}{P_i},\quad h_*=\frac zB=\frac{\eta(1-b)}u,\quad d_*=\frac dA=\frac{\theta(1-a)}u.$$
By (1), $a,b\in(0,1]$ and $uz\le B(1-b)$, $ud\le A(1-a)$, so we may choose $\eta,\theta\in[0,1]$ (any value if $b=1$, resp. $a=1$, since then $z=0$, resp. $d=0$). **So each graph with $1\le u\le3$ gives a point $(u,a,b,i,j,\eta,\theta)$ of the box $\mathcal B=[1,3]\times[0,1]^6$.**

Fix $0\le m\le0.35$ (then $\Delta\ge0.65u-0.05>0$) and $Z\ge0$, and use (3) with $\alpha=\frac12+Z(r_0-r_1)$. Since $u-1=r_0+r_1$, we get $(u-r_0)\alpha+(1+r_0)(1-\alpha)=\frac{u+1}2-Zi(u-1)^2$ and $\alpha(1-\alpha)=\frac14-Z^2i(u-1)^2$. Multiplying (3) by $u/(AB)$ and subtracting $R(1+m)\Delta$ gives $(\rho-R)(1+m)\Delta\le F(\xi,\zeta,h_*,d_*,i)$, where
$$F(\xi,\zeta,h,d,i)=u\Big\{1-m^2(u+3)\xi+q\big[h+\zeta\big(\tfrac{u+1}2-Zi(u-1)^2\big)\big]+p\,\zeta\big[\tfrac14-Z^2i(u-1)^2\big]\Big\}-R(1+m)\Delta,$$
$q=1-2m+m^2(u-1)\xi$ ($=Q/A$) and $p=1-u-8m+4m\Delta d+[2m(u+1)^2-m^2(u-1)^2]\xi$ ($=P_0/A$). The swapped (3), with $\alpha=\frac12+Z(s_0-s_1)$, gives $(\rho-R)(1+m)\Delta\le F(\zeta,\xi,d_*,h_*,j)$.

Dividing (4) by $AB$: $\mathcal G(\rho):=H_0K_0-G_0(\rho)V'\ge0$ with $H_0=2v-16+4d_*+(5u+3)\xi$, $K_0=2v-16+4h_*+(5u+3)\zeta$ and $G_0(\rho)=(v-16)\rho/u+6(\xi+\zeta)+4(d_*\zeta+h_*\xi)+8d_*h_*+(2-2u)\xi\zeta$. As $\partial_\rho\mathcal G=-(v-16)V'/u<0$, $\rho>R$ implies $\mathcal G(R)>0$.

*Contradiction scheme.* If $\rho>R$, both $F$ values and $\mathcal G(R)$ are positive (as $(1+m)\Delta>0$), so for every admissible choice of $(m,Z,v)$ and every $\lambda\ge0$,
$$\mathcal P:=-u^2P_iP_j\big[F(\xi,\zeta,h_*,d_*,i)+F(\zeta,\xi,d_*,h_*,j)+\lambda\,\mathcal G(R)\big]<0.\tag{5}$$
After clearing denominators, $\mathcal P$ is the polynomial
$$\mathcal P=-\big[T_1(a,b,i,j,\eta,\theta)+T_1(b,a,j,i,\theta,\eta)+\lambda\,T_3\big],\tag{6}$$
$$\begin{aligned}
T_1={}&u^2P_i\big\{u[P_j-4m^2(u+3)a]+\eta(1-b)\,\mathcal Q\big\}-R(1+m)\Delta u^2P_iP_j\\
&+4bu^2\big\{u\,c_i\,\mathcal Q+e_i\big[u(1-u-8m)P_j+4m\Delta\theta(1-a)P_j+4u\kappa a\big]\big\},\\
T_3={}&\big\{P_j[u(2v-16)+4\theta(1-a)]+4u(5u+3)a\big\}\\
&\times\big\{P_i[u(2v-16)+4\eta(1-b)]+4u(5u+3)b\big\}-V'\,\Gamma,\\
\Gamma={}&(v-16)RuP_iP_j+24u^2(aP_i+bP_j)+16u[\theta(1-a)bP_j+\eta(1-b)aP_i]\\
&+8\theta\eta(1-a)(1-b)P_iP_j+32(1-u)u^2ab,
\end{aligned}$$
with $\mathcal Q=(1-2m)P_j+4m^2(u-1)a$, $c_i=\frac{u+1}2-Zi(u-1)^2$, $e_i=\frac14-Z^2i(u-1)^2$, $\kappa=2m(u+1)^2-m^2(u-1)^2$. ($T_1=u^2P_iP_jF(\xi,\zeta,h_*,d_*,i)$ and $T_3=u^2P_iP_j\mathcal G(R)$; the substitution $T_1(b,a,j,i,\theta,\eta)$ exchanges $P_i$ and $P_j$.) In each product in (6) each of $a,b,i,j,\eta,\theta$ occurs at most once ($i$ enters only through $P_i,c_i,e_i$ and $j$ only through $P_j,c_j,e_j$, and no product contains two of these factors with the same index), so **$\mathcal P$ is affine in each of $a,b,i,j,\eta,\theta$ separately**, and it has degree at most $8$ in $u$ (`check_flint.py` confirms both and that (6) equals (5)).

Hence the Theorem follows once we exhibit, for every point of $\mathcal B$, admissible $m\in[0,0.35]$, $Z\ge0$, $v\in(0,2]$ and $\lambda\ge0$ (any $v$ if $\lambda=0$) with $\mathcal P\ge0$. The certificate does this on the cells of a finite subdivision.

# 9. The certificate and how to check it

`certificate.txt` has a first data line `76/75` (the value of $R$) and $74$ rows `path M Zc Vc Lc`, meaning $m=M/100$, $Z=Z_c/100$, $v=V_c/100$, $\lambda=L_c/1000$ (lines starting with `#` are comments). A path is a word in $\{0,1\}$ naming a cell of the dyadic subdivision of $[1,3]\times[0,1]\times[0,1]$ in the coordinates $(u,a,b)$: bit number $k$ (from $0$) halves coordinate $k\bmod 3$ of the current cell, $0$ keeping the lower half and $1$ the upper half. A checker must verify:

1. **Tiling.** The paths form a complete prefix code: none is a prefix of another and $\sum 2^{-\mathrm{length}}=1$. Equivalently, recursive bisection from the root, stopping exactly at listed paths, terminates and uses every row once.
2. **Ranges.** $R\ge78/77$ (so that Section 7 covers $u\ge3$), $0\le m\le 0.35$, $Z\ge0$, $\lambda\ge0$, and $0<v\le2$ whenever $\lambda>0$.
3. **Positivity.** For a cell $[l,h]\times[a_0,a_1]\times[b_0,b_1]$ and each of the $64$ vertices $(a,b,i,j,\eta,\theta)\in\{a_0,a_1\}\times\{b_0,b_1\}\times\{0,1\}^4$, the univariate polynomial $p(u)=\mathcal P$ from (6) is $\ge0$ on $[l,h]$. Since $\mathcal P$ is affine in each of the six variables, for fixed $u$ its minimum over the cell's six-dimensional box is attained at a vertex; so this gives $\mathcal P\ge0$ on the whole cell. A sufficient exact test: write $p(l+(h-l)s)=\sum_{t=0}^{8}q_ts^t$; its Bernstein coefficients of degree $8$ are $\beta_k=\sum_{t\le k}\binom kt\binom8t^{-1}q_t$, and $p(l+(h-l)s)=\sum_k\beta_k\binom8ks^k(1-s)^{8-k}$, so $\beta_0,\dots,\beta_8\ge0$ implies $p\ge0$ on $[l,h]$.

All $74\times64=4736$ tests pass in exact rational arithmetic. `check.py` (standard library only) evaluates (6) and uses the Bernstein test; `check_flint.py` (python-flint) builds $\mathcal P$ from the uncleared definitions of Section 8, checks polynomiality, multiaffinity and agreement with (6), checks the tiling as a prefix code, and proves positivity by exact factorisation over $\mathbb Q$ and Sturm sequences. This completes the proof for $1\le u\le3$; with Section 7, $\rho\le76/75$ always. $\square$

The parameters use $m\le0.16$, $Z\le0.5$, $v\le2$, $\lambda\le0.074$; the cells have depth $3$ to $14$. The certificate was found by a search over rational parameters with adaptive subdivision; the search is not needed to check it.

# 10. Lean proof

The folder `lean/` contains a proof of the Theorem in Lean 4 (v4.36.0, with Mathlib), in two forms, neither with further hypotheses:

* `Full.edge_bound_7675`, for finite loopless multigraphs with nonnegative weights, with the definitions of [KL]; loops are never in a forest, so they do not matter;
* `Full.bound_7675_simple`, for finite simple graphs, in terms of sums over acyclic edge sets in the sense of Mathlib.

Both use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean proof takes matrix stability, the three-point and pairing inequalities and the case of a common vertex from [KL], ported to this version of Lean with changes only inside proofs (listed in `lean/PORT.md`), and proves the rest: inequalities (1), (3) and (4), [K, Proposition 4.1], the reduction and the certificate, whose $74$ cells are checked by the Lean kernel. So the Theorem does not depend on the correctness of the text of [K] or on the Python checkers, only on the statement being the intended one and on Lean itself.

# 11. Remarks on the method

*The constant is a limit of the method, not of graphs.* In exact tests on random weighted graphs we never saw $\rho>1$. The branch $u\ge3$ (Section 7) is worth $78/77=1.01298\ldots$, so the present split cannot go below that value. More fundamentally, a numerical optimisation over the fifteen normalised terminal weights subject to the inputs used here (the three-point and pairing inequalities of [K], and the stability inequality of Section 4 (S) for **every** real symmetric shift $S$ and every pair of rank-one directions on the four terminals, not only the shifts used above) found a point satisfying all of them, up to floating-point accuracy, with $\rho\approx1.0124$. If that point is genuinely feasible, no argument that uses only these inputs can prove a constant below about $1.0124$; reaching the conjectured constant $1$ needs further information about graphs. This is a numerical observation from a local search (in a subspace symmetric under the relabellings preserving $\{e,f\}$), not a theorem.

# 12. Use of AI

The two matrix shifts of Sections 5 and 6, the compactification of Section 8 and the certificate were found by OpenAI's GPT-6.3 Astra, working from research notes on this problem prepared with Anthropic's Claude. The argument was then checked by Claude: every formula was re-derived independently, the certificate was verified by independently written checkers using different positivity tests, and the inequalities (1) to (4) and the reduction were tested in exact arithmetic on several thousand random multigraphs with weights spread over up to fifteen decades. The Lean proof was written by Claude on top of [KL]. The text of this note was drafted with Claude. The author (Ignacio Bolívar Centeno) takes responsibility for its content.

# 13. Limitations

* The written proof depends on four results of [K], an unrefereed preprint (version 1 of 2026-12-14). We did not write out new proofs of its Theorems 1.3 and 3.1; they are checked by Lean as part of Section 10 and were confirmed in exact arithmetic on all our test graphs.
* Sections 8 and 9 rest on a computer check. The check is exact and short, and two independently written checkers and the Lean kernel agree, but it is not a proof readable line by line; the identities (2) and (4) are verified symbolically (`identities.py`) rather than written out.
* The improvement over $1.018781$ is modest, and the method cannot go much further (Section 11). The conjecture itself remains open.

# References

[Ba] J. Basdekis, A covariance inequality for random forests, the three-terminal inequality, and the constant 9/8, Figshare, doi:10.6084/m9.figshare.35281558.v1, version 1, 2026-12-11.

[BH] P. Brändén and J. Huh, Lorentzian polynomials, Ann. of Math. 192 (2020).

[CZWT] Z. Chen, J. Zhan, Q. Wang and H. Tang, Stable vertex marks and negative correlation in weighted forests, Zenodo, doi:10.5281/zenodo.23181238, version 1.3.18, 2026-10-10.

[GW] G. R. Grimmett and S. N. Winkler, Negative association in uniform forests and connected graphs, Random Structures Algorithms 24 (2004), 444-460.

[K] Astra, Claude and Carbon, directed by I. Kortchemski, Connectivity inequalities and approximate negative correlation in random spanning forests, Hexagon preprint hexagon:2612.02026, version 1, 2026-12-14.

[KL] I. Kortchemski, forest-correlations (Lean 4 formalisation of [K]), https://github.com/igor-kortchemski/forest-correlations, commit 44cb4121.

[KN] J. Kahn and M. Neiman, Negative correlation and log-concavity, Random Structures Algorithms 37 (2010), 367-388.

[LL] J. Leake and A. Li, Beyond the Bochner method: optimal spectral gaps for block dynamics of spin systems like the O(N) model, arXiv:2611.05228v1, 2026-11-03.

[Pu] K. Purbhoo, Negative correlation for spanning forests, arXiv:2612.21051v1, 2026-12-13.

[S] S. Schubr, Stable stars, rank-one replacement and negative edge correlation in random forests, Zenodo, doi:10.5281/zenodo.25314130, edition 2, 2026-12-17.
