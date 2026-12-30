# The Erdős–Hajnal Property for a Pentagon with a Pendant Edge

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Either a graph contains a pentagon with a single leaf as an induced subgraph, or it has a large group of vertices in which every pair is joined or no pair is joined. The guaranteed group size grows at least as a fixed power of the number of vertices.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 statements](lean/PalomarChallenge.lean) · [Verification script](verify/verify_c5_pendant.py)

## Main result

Let $L$ be the six-vertex prime graph formed by attaching a single pendant edge to a five-cycle $C_5$ (vertices $\{0,1,2,3,4,5\}$ and edges $01, 12, 23, 34, 40, 05$).

- **Erdős–Hajnal property (Theorem 1).** Every $L$-free graph and every $\overline{L}$-free graph on $n \ge 1$ vertices contains a clique or an independent set of size at least $n^c$, for an explicit absolute constant $c > 0$.
- **Polynomial Rödl property (Corollary 2).** Every $L$-free or $\overline{L}$-free graph on $n \ge 1$ vertices contains a $p$-restricted induced subgraph of order at least $p^{q_0} n$ ($0 < p \le 2^{-16}$, extending to all $0 < p \le 1/2$).

The proof is self-contained. It adapts Ruilin Shi's sampling, prime-extraction, sunflower, list-alignment, and metric-cell method (`hexagon:2612.08163v1`, with lemma-level citations and self-contained reproofs throughout) and adds a pentagon-comparison analysis of connected diagonal discrepancy sets, a second-pin three-label embedding with outside-role exclusion, and a five-row outside-vertex completion lemma.

## Reproducing the checks

```sh
# Standalone Python verifier + YAML check + LaTeX build (<5s):
./verify_all.sh --python-only

# Lean 4.37.0 build, kernel replay, axiom audit, and statement comparator:
./verify_all.sh --lean-only
```

## Layout

- [`paper/`](paper/): Manuscript (`paper.tex` and `paper.pdf`).
- [`lean/`](lean/): Lean 4.37.0 library (`EhC5Leaf`) checking local forced-$L$ embeddings, canonical nonsurvivor witnesses, the $1{,}024$-assignment outside-vertex completion lemma, and selected constant-chain inequalities.
- [`verify/verify_c5_pendant.py`](verify/verify_c5_pendant.py): Standard-library Python verifier checking the finite case analyses, blind discrepancy search, exact integer constant chain, and limitation witnesses.

## About

**Scope.** Lean 4.37.0 checks only local combinatorial embeddings, canonical nonsurvivor witnesses, the $1{,}024$-case outside-vertex completion lemma, and symbolic constant-chain inequalities (using only standard axioms). The global probabilistic and structural proof of Theorem 1 and Corollary 2 is written on paper in [`paper/paper.pdf`](paper/paper.pdf) and is not formalized in Lean.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to finite certificate search, exposition, verification scripts, and Lean code. I have not checked every line of the written proofs by hand, and the manuscript has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code, Lean sources, and verification scripts are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff).
