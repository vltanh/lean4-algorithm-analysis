# Credits

## Project

* The-Anh Vu-Le ([vltanh](https://github.com/vltanh)) is the author and maintainer. He determined the scope of the library and the focus on correctness, complexity and reuse.
* The original graph algorithm development credits OpenAI Codex for the Lean work, tests and manuscript. Its model version and resource use are unrecorded.
* The cost calculus, scalar test theory, application proofs, literature review, manuscripts and verification used OpenAI Codex CLI 0.178.0 with GPT-6 and the [formalize-math-paper procedure](https://github.com/vltanh/formalize-math-paper) 4.8.3. Separate GPT-6 sessions worked on algorithms, cost proofs, independent checks of the mathematics, source alignment and related work. Lean, the comparator and executable tests check different aspects of the artifact. No independent human review is claimed.

## Upstream material

[The Nagamochi and Ibaraki project](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da), maintained by The-Anh Vu-Le, supplies the machine, hollow heap, linked-list lemmas, cut programs and a CAPFOREST budget argument. Its [credits](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/docs/Nagamochi1992/CREDITS.md) describe the use of Claude Code. [The Goldberg project](https://github.com/formal-network-science/lean4-goldberg1984/tree/6eb691aaa6234fd0042287aaa802cf5353f37be1), also maintained by The-Anh Vu-Le, supplies the [renaming](../AlgorithmAnalysis/RAM/Rename.lean) of registers and arrays. [NOTICE](../NOTICE) identifies the modified portions and [LICENSE](../LICENSE) gives the Apache 2.0 terms.

The [article](paper/main.pdf), [companion](paper/supporting_results.pdf) and [prior work](prior-work.md) cite the order theory, algorithms, cost models and related formalizations. The [verification guide](verification.md) distinguishes local proofs from the upstream graph theorems.
