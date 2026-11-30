# S4 and executable quotation

## Dual-context S4

In `Δ ؛ Γ ⊢ A`, a box body can use the modal assumptions in `Δ`. Opening a box substitutes its payload throughout the body of the `letbox`, including beneath further boxes. Ordinary β-reduction stops at a box. Both presentations share the same formula types and applicative assemblies. [Dual-context entry point](DualContext.agda) · [Hilbert entry point](Hilbert.agda)

| Module | What to look for |
| --- | --- |
| [Syntax](DualContext/Syntax.agda) | Terms, substitution, runtime reduction, and contexts with an ordinary hole. |
| [Observation](DualContext/Observation.agda) | `evaluate-box` produces a source payload `p` and a trace `t ↠ box p`. |
| [SystemF](DualContext/SystemF.agda) | `compile` and `compile-open` emit System F terms. `tracker` abstracts the boxed and ordinary inputs of an open judgment. |
| [Assemblies](DualContext/Assemblies.agda) | `tracks-context` proves that the tracker realizes the denotation. `open-soundness` covers closing substitutions, and `reduction-sound` covers each source step. |
| [Adequacy](DualContext/Adequacy.agda) | `compile t ↠ quote (compile p)` for the payload observed by the source. `open-adequacy` handles computed modal inputs. `assembly⇒contextual` compares observations at every type instance. |

The compiler and the model share the clauses for `lam`, `box`, and `letbox` in `interpret`. For example, `let box u = box p in box (box u)` produces the quotation of the quotation of the compiled `p`, preserving any redexes inside it. The proofs that the interpretation respects environments, renaming, and substitution are collected with that definition. [Interpretation](DualContext/Interpretation.agda) · [Properties](DualContext/Interpretation/Properties.agda)
