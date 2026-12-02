# Dated addendum 2026-12-01: Record observations (object/ stays pinned)

Written by the pod manager after the Record verdict (falsifier-record/verdict.md,
17cf19a, landed 866565a, "0 blocking reds"). object/theorem.md and
object/proof.md are pinned by proof-of-record.json (4fd6960) and are not
edited; these notes govern wherever a later text (Challenge, paper, site)
restates them.

1. **Credit correction (Record observation 1, confirmed by the pod manager).**
   object/theorem.md "Required credits" credits arXiv:1805.04765 with
   "Theorem 4.3 (T4)". That is wrong: in arXiv:1805.04765 the theorem is
   Theorem 4 (polynomial-time decision of r(G) <= 2; local copy
   shadow/CS-readability3/audit-gpt/small-readability.txt line 165), and its
   line 768 cites "[6, Theorem 4.3]", i.e. arXiv:1504.04616 Theorem 4.3, the
   exhaustion-tree result already credited in the 1504.04616 bullet. The
   1805.04765 credit reads: the definition of readability, and Theorem 4
   (r(G) <= 2 is decidable in polynomial time; the reason digraph k = 3 is
   left undecided by the source/sink embedding). The error came from the
   pod charter addendum's credit list; no statement or proof step uses it.
2. **Corollary D1 at k = 4 (Record observation 2).** For k = 4 the proof of
   D1 applies (H3) directly, at girth g' = max(g, 8), since (H3) is stated
   for g >= 8; a graph of girth >= g' has girth >= g. No statement changes.
