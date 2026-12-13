# Proof of the Erdős–Nešetřil Conjecture at Maximum Degree Four

**Peiwei Wu and Qian Peng** · Version 1.1.0 · December 14, 2026  
[Release v1.1.0](https://github.com/zxcipo753/erdos-nesetril-conjecture-maximum-degree-four/releases/tag/v1.1.0) · [Zenodo concept DOI 10.5281/zenodo.25164230](https://doi.org/10.5281/zenodo.25164230) · [Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Supplementary Python program](verify.py)

## Main results

**Theorem 1 (Erdős–Nešetřil Conjecture at $\Delta \le 4$).** Every finite simple graph $G$ with maximum degree $\Delta(G) \le 4$ admits a strong edge coloring using at most $20$ colors, i.e., $\chi'_s(G) \le 20$, with no girth, density, bipartiteness, or connectivity hypotheses. Equality holds for the pentagon blowup $C_5[I_2]$ (a $4$-regular graph on $10$ vertices with $20$ edges). The proof yields a polynomial-time constructive algorithm.

**Theorem 2 (General $2t$-Coloring Criterion).** Let $t \ge 1$ be an integer and let $D$ be a finite simple graph with $\Delta(D) < 3t$. Define the reciprocal degree weight $p_{D,t}(z) = \frac{1}{3t - d_D(z)}$ and $p_{D,t}(U) = \sum_{z \in U} p_{D,t}(z)$. If $p_{D,t}(Q) \le \frac{8}{5}$ for every clique $Q$ of $D$, then $\chi(D) \le 2t$. At $t = 10$, any graph $D$ with $\Delta(D) \le 24$ whose cliques satisfy $\sum_{z \in Q} \frac{1}{30 - d_D(z)} \le \frac{8}{5}$ is $20$-colorable.

## Proof overview

1. **Moving bipartite groups and even-tree potential (Theorem 2).** Partition the vertices outside a hole $x$ into $t$ bipartite groups, lexicographically minimizing $\bigl(\sum_B (e(B) + b(B)),\, \sum_B e(B)\bigr)$, where $e(B)$ counts induced edges and $b(B)$ counts even-order tree components. Every tight group yields an isolated induced odd cycle through the hole (Lemma 3). Expanding each recorded even path from its first tight witness builds a finite tree of distinct holes; a transfer inequality forces each external eligible hole of a path of even order $r \ge 4$ to attach to three consecutive cycle vertices, double-covering the eligible holes by $r+1$ cliques of weight at most $8/5$ each, so $p(X_P) \le \frac{r+1}{2}\cdot\frac{8}{5} \le r$ (and $p(X_P) \le \frac{8}{5} < 2$ for $r = 2$).
2. **Host reductions (Lemmas 4–5).** On a vertex-minimal (edge-maximal tie-break) counterexample $G$, any strong $20$-coloring of the nontriangular sites extends over all triangular sites via Hall's criterion, and a minimal induced non-$20$-colorable conflict subgraph $H \subseteq J(G)$ on nontriangular sites forces $G$ to be $4$-regular with vertex-disjoint triangles avoiding all four-cycles. Lemma 4 excludes $K_{2,3}$ via an auxiliary edge for $k = 3$, Hall bounds, and a weighted clique-counting repetition inequality. Lemma 5 excludes triangles in the common-neighbor graphs $S_v$ via a $10$-edge patch with conflict graph $K_{10} - 3K_2$.
3. **Clique weight closure.** Every clique $Q$ in $H$ satisfies $|Q| \le 10$ with at most $7$ sites of full conflict degree $24$, yielding
   $$p_H(Q) \le \frac{7}{6} + \frac{3}{7} = \frac{67}{42} = \frac{8}{5} - \frac{1}{210} < \frac{8}{5},$$
   contradicting Theorem 2.
4. **Polynomial-time algorithm and independent appendices.** Both Theorem 2 and the host reductions execute constructively in polynomial time. Appendix A gives an independent exhaustive finite-search proof of the sharp clique bound $\sum_{e \in Q} \frac{1}{6 + s_G(e)} \le \frac{55}{36} < \frac{8}{5}$ across $10{,}733$ leaves (attained at a $13$-edge configuration) bypassing Lemma 5; Appendix B independently verifies the three-square patch coefficient $+6$ via the Combinatorial Nullstellensatz.

## Reproduction (PDF and Python checks)

Compile the manuscript with Tectonic:

```sh
tectonic main.tex
```

Run the self-contained pure-standard-library verification script (`verify.py`, Python 3.9+, exact integer/rational arithmetic, zero floating-point operations):

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify.py --mode primary
```

The script checks the sharp $20$-clique witness, degree and potential inequalities, small exchanges and transfers, Hall subfamilies ($2{,}667$ for Lemma 4 and $1{,}992$ for Lemma 5), all $10{,}733$ successful leaves and the $13$-edge equality example of Appendix A, both determinant and $96$-term grid evaluations of coefficient $+6$ in Appendix B, the constructive algorithm `strong_coloring(n, edges)`, and $77$ negative controls (`NC01`–`NC77`), exiting `0` with `PASS` and deterministic stdout SHA-256 `bc93cc8053a52e206ddfe3c2a2a720d58523cf0b70241ae5385e4237c3a5065b`.

## Authors and citation

- **Peiwei Wu** — ORCID `0009-0008-3096-1669`
- **Qian Peng** (corresponding author, `qianpeng@student.unimelb.edu.au`) — ORCID `0009-0009-2486-2485`

See [`CITATION.cff`](CITATION.cff) for citation metadata.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
