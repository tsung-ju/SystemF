module CombinedQuotation.Hilbert.Compiler where

open import CombinedQuotation.Hilbert.Model
import Bimodal.Hilbert as H
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong)
import SystemF as F
import CombinedQuotation as Q
import CombinedQuotation.Interactions as Mix
import ChurchEncoding as I
open import SystemF.Applicative using (module Combinators)
open import Data.Nat.Base using (ℕ)
open F using (Closed; _·_; _—↠_; ·-congₗ; ·-congᵣ; —↠-trans)
open F.—↠-Reasoning

module FixedPoint where
  -- Given the explicit name of g, construct the explicit name of g ⌜g⌝.
  -- The S combinator shares its argument in the emitted program.
  diagonal : (A : F.Type F.∅) → Closed (Q.⊠ (I.Code F.⇒ A) F.⇒ Q.⊠ A)
  diagonal A = Combinators.s · Q.`K · Combinators.compose (Mix.box-code (I.Code F.⇒ A)) Q.forget

  diagonal-quote : ∀ {A} (g : Closed (I.Code F.⇒ A)) → diagonal A · Q.`quote g —↠ Q.`quote (g · I.⌜ g ⌝)
  diagonal-quote {A} g =
    begin
      diagonal A · Q.`quote g
    —↠⟨ Combinators.s-β Q.`K named (Q.`quote g) ⟩
      Q.`K · Q.`quote g · (named · Q.`quote g)
    —↠⟨ ·-congᵣ (Combinators.compose-β box Q.forget (Q.`quote g)) ⟩
      Q.`K · Q.`quote g · (box · (Q.forget · Q.`quote g))
    —↠⟨ ·-congᵣ (·-congᵣ (Q.forget-quote g)) ⟩
      Q.`K · Q.`quote g · (box · I.⌜ g ⌝)
    —↠⟨ ·-congᵣ (Mix.box-code-β (I.Code F.⇒ A) (I.term-tree g)) ⟩
      Q.`K · Q.`quote g · Q.`quote I.⌜ g ⌝
    —↠⟨ Q.K-quote g I.⌜ g ⌝ ⟩
      Q.`quote (g · I.⌜ g ⌝)
    ∎
    where
      box = Mix.box-code (I.Code F.⇒ A)
      named = Combinators.compose box Q.forget

-- Closed functions for the three unary name constructors.
module NamePrograms where
  explicit : ∀ {A} → Closed (Q.⊠ A F.⇒ Q.⊠ (Q.⊠ A))
  explicit = F.ƛ (F.rename F.S_ Q.`4 · F.` F.Z)

  explicit-β : ∀ {A} (x : Closed (Q.⊠ A)) → explicit · x —↠ Q.`4 · x
  explicit-β x =
    begin
      explicit · x
    —→⟨ F.β-ƛ ⟩
      (F.rename F.S_ Q.`4 F.[ x ]) · x
    ≡⟨ cong (_· x) (F.cancel Q.`4 x) ⟩
      Q.`4 · x
    ∎

  implicit : ∀ A → Closed (Q.⊠ A F.⇒ Q.⊠ I.Code)
  implicit A = Combinators.compose (Mix.box-code A) Q.forget

  fix : ∀ A → Closed (Q.⊠ (I.Code F.⇒ A) F.⇒ Q.⊠ A)
  fix A = Combinators.compose (FixedPoint.diagonal A) (Q.`K · Q.`quote (I.stepAt A))

module Emit (atoms : ℕ → Object) where
  open FixedPoint
  open Interpretation atoms renaming (compile to literal; compile-step to literal-step; compile-steps to literal-steps)
  open Object using (ty; asm)

  -- Each recursive result occurs once. Build a name when the program runs,
  -- including for nested quotation and the self-reference in a fixed point.
  name : ∀ {A} → H.⊢ A → Closed (Q.⊠ (ty ⟦ A ⟧))
  name (H.prim c) = Q.`quote (literal (H.prim c))
  name (f H.· x) = Q.`K · name f · name x
  name (H.nec H.E t) = NamePrograms.explicit · name t
  name (H.nec {A} H.I t) = NamePrograms.implicit (ty ⟦ A ⟧) · name t
  name (H.fix {A} f) = NamePrograms.fix (ty ⟦ A ⟧) · name f

  name-correct : ∀ {A} (t : H.⊢ A) → name t —↠ Q.`quote (literal t)
  name-correct (H.prim c) = F.done _
  name-correct (f H.· x) = —↠-trans (Q.apply-both (F.done _) (name-correct f) (name-correct x))
    (Q.K-quote (literal f) (literal x))
  name-correct (H.nec H.E t) = —↠-trans (NamePrograms.explicit-β (name t))
    (—↠-trans (·-congᵣ (name-correct t)) (Q.four-quote (literal t)))
  name-correct (H.nec {A} H.I t) = —↠-trans (Combinators.compose-β box Q.forget (name t))
    (—↠-trans (·-congᵣ (—↠-trans (·-congᵣ (name-correct t)) (Q.forget-quote (literal t))))
      (Mix.box-code-β (ty ⟦ A ⟧) (I.term-tree (literal t))))
    where box = Mix.box-code (ty ⟦ A ⟧)
  name-correct (H.fix {A} f) = —↠-trans (Combinators.compose-β (diagonal T) (Q.`K · Q.`quote step) (name f))
    (—↠-trans (·-congᵣ (—↠-trans (·-congᵣ (name-correct f)) (Q.K-quote step (literal f))))
      (diagonal-quote (step · literal f)))
    where
      T = ty ⟦ A ⟧
      step = I.stepAt T

  compile : ∀ {A} → H.⊢ A → Closed (ty ⟦ A ⟧)
  compile t = Q.`unquote · name t

  compile-correct : ∀ {A} (t : H.⊢ A) → compile t —↠ literal t
  compile-correct t = —↠-trans (·-congᵣ (name-correct t)) (Q.unquote-quote (literal t))

  compile-step : ∀ {A} {t u : H.⊢ A} → t H.—→ u → compile t —↠ literal u
  compile-step {t = t} h = —↠-trans (compile-correct t) (literal-step h)

  compile-steps : ∀ {A} {t u : H.⊢ A} → t H.—↠ u → compile t —↠ literal u
  compile-steps {t = t} h = —↠-trans (compile-correct t) (literal-steps h)

  compile-realises : ∀ {A} (t : H.⊢ A) n → Asm.Real (asm ⟦ A ⟧) n (compile t) (Asm.map (denote t) n _)
  compile-realises {A} t n = Asm.expand (asm ⟦ A ⟧) n (compile-correct t) (realises (sound t) n)
