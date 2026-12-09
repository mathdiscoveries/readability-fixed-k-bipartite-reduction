# High-girth P4-rule characterization and forcing-tree reduction of fixed-k bipartite and digraph readability to k = 3

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/readability-fixed-k-bipartite-reduction
- **Repository:** https://github.com/mathdiscoveries/readability-fixed-k-bipartite-reduction
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Rayan Chikhi, Paul Medvedev, Martin Milanič, Sofya Raskhodnikova**, *"On the readability of overlap digraphs"* ([arXiv:1504.04616](https://arxiv.org/abs/1504.04616)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of bipartite and digraph readability , P_4-rule and labeling construction, Theorem 3.1 (trees), Theorem 3.2 (strict P_4-rule factor-2 bracket), Theorem 3.3 (hub.
- **Rayan Chikhi, Vladan Jovičić, Stefan Kratsch, Paul Medvedev, Martin Milanič, Sofya Raskhodnikova, Nithin Varma**, *"Bipartite graphs of small readability"* ([arXiv:1805.04765](https://arxiv.org/abs/1805.04765)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Bipartite readability definition , Theorem 4 of arXiv:1805.04765v1 (polynomial-time decision of r(G) <= 2), exponential general upper bound 2^{Delta+1}-1 / O(2^n), and open status of testing r(G). Published/alternate record: https://tomasz-radzik.github.io/IWOCA/problems/Milanic2015.pdf.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
