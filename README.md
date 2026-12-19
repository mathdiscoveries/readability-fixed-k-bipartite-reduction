# High-girth P4-rule characterization and forcing-tree reductions from k = 3 bipartite readability to larger fixed-k bipartite and digraph readability

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/readability-fixed-k-bipartite-reduction
- **Repository:** https://github.com/mathdiscoveries/readability-fixed-k-bipartite-reduction
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders for the 22 compared theorem statements, while `Solution.lean` and the audited library (`ReadabilityFixedKBipartiteReduction/`) contain zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

## Prior Work and Antecedents

- **Rayan Chikhi, Paul Medvedev, Martin Milanič, and Sofya Raskhodnikova**, *"On the readability of overlap digraphs"* (`https://arxiv.org/abs/1504.04616`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Definitions of bipartite and digraph readability, P_4-rule and labeling construction, Theorem 3.1 (trees), and Theorem 3.2 (strict P_4-rule factor-2 bracket).
- **Rayan Chikhi, Vladan Jovičić, Stefan Kratsch, Paul Medvedev, et al.**, *"Bipartite graphs of small readability"* (`https://arxiv.org/abs/1805.04765`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Bipartite readability definition, Theorem 4 of arXiv:1805.04765v1 (polynomial-time decision of r(G) <= 2), and exponential general upper bound.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
