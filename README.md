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
- **Vladan Jovičić**, *"Readability of digraphs and bipartite graphs"* (`https://arxiv.org/abs/1612.07113`) — Background, not used in the Lean proofs. Records the complexity of computing bipartite and digraph readability as open. Final Project Paper, University of Primorska, FAMNIT (July 2016), arXiv:1612.07113.
- **Martin Milanič**, *"Readability of bipartite graphs"* (`https://tomasz-radzik.github.io/IWOCA/problems/Milanic2015.pdf`) — Problem sheet that asks for the complexity of testing r(G) <= k for every constant k >= 3. IWOCA 2015 Open Problems (16 October 2015), pp. 1–2.
- **Marília D. V. Braga and João Meidanis**, *"An algorithm that builds a set of strings given its overlap graph"* (`https://doi.org/10.1007/3-540-45995-2_10`) — Background, not used in the Lean proofs. Existence of an overlap labeling for every finite digraph and the exponential upper bound, as quoted in arXiv:1504.04616 and arXiv:1805.04765. LATIN 2002: Theoretical Informatics, Lecture Notes in Computer Science, Springer (2002), 52–63.
- **Piotr Formanowicz, Marta Kasprzak, and Piotr Wawrzyniak**, *"Labeled Graphs in Life Sciences — Two Important Applications"* (`https://doi.org/10.1007/978-3-030-76787-7_10`) — Found by the logged search; paywalled, not read. No statement rests on it. Graph-Based Modelling in Science, Technology and Art, Springer (2021), 201–217.
- **Marta Kasprzak**, *"Classification of de Bruijn-based labeled digraphs"* (`https://doi.org/10.1016/j.dam.2016.10.014`) — Found by the logged search; not read. No statement rests on it. Discrete Applied Mathematics 234 (2018), 86–92.
- **Daniel Gonçalves and Pascal Ochem**, *"On star and caterpillar arboricity"* (`https://doi.org/10.1016/j.disc.2008.01.041`) — Background, not used in the Lean proofs. Section 4.1 attaches cyclic vertex gadgets for star arboricity; the companion paper contrasts them with the acyclic blocker B_{K,k}. Discrete Mathematics 309 (2009), 3694–3702.
- **Virginia Ardévol Martínez**, *"Structural and Algorithmic Aspects of (Multiple) Interval Graphs"* (`https://doi.org/10.70675/e6355c4bz172az40e5z90a6ze5635bc0e918`) — Background, not used in the Lean proofs. Page 9 mentions unpublished preliminary work on readability, without statements or proofs. PhD thesis, Université Paris Dauphine–PSL (2024), tel-04852077.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
