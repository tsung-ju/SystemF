module SystemF.Applicative where

import Relation.Binary.PropositionalEquality as P
open import Structures using (Applicative)
import SystemF as F
open F using (Closed; _·_; _—↠_)

module Combinators where
  open F using (ƛ_; `_; Z; S_; rename; _[_]; β-ƛ; ξ-·ₗ)
  open F.—↠-Reasoning

  open F public using () renaming (cancel to cancel-weaken)

  compose : ∀ {A B D} → Closed (B F.⇒ D) → Closed (A F.⇒ B) → Closed (A F.⇒ D)
  compose g f = ƛ rename S_ g · (rename S_ f · ` Z)

  compose-β : ∀ {A B D} (g : Closed (B F.⇒ D)) (f : Closed (A F.⇒ B)) (x : Closed A)
    → compose g f · x —↠ g · (f · x)
  compose-β g f x =
    begin
      compose g f · x
    —→⟨ β-ƛ ⟩
      (rename S_ g [ x ]) · ((rename S_ f [ x ]) · x)
    ≡⟨ P.cong₂ (λ g′ f′ → g′ · (f′ · x)) (cancel-weaken g x) (cancel-weaken f x) ⟩
      g · (f · x)
    ∎

  k-β : ∀ {A B} (M : Closed A) (N : Closed B) → (ƛ ƛ ` S Z) · M · N —↠ M
  k-β M N =
    begin
      (ƛ ƛ ` S Z) · M · N
    —→⟨ ξ-·ₗ β-ƛ ⟩
      (ƛ rename S_ M) · N
    —→⟨ β-ƛ ⟩
      rename S_ M [ N ]
    ≡⟨ cancel-weaken M N ⟩
      M
    ∎

  s : ∀ {A B C} → Closed ((A F.⇒ B F.⇒ C) F.⇒ (A F.⇒ B) F.⇒ A F.⇒ C)
  s = ƛ ƛ ƛ (` S S Z · ` Z · (` S Z · ` Z))

  s-β : ∀ {A B C} (f : Closed (A F.⇒ B F.⇒ C)) (g : Closed (A F.⇒ B)) (x : Closed A)
    → s · f · g · x —↠ f · x · (g · x)
  s-β f g x =
    begin
      s · f · g · x
    —→⟨ ξ-·ₗ (ξ-·ₗ β-ƛ) ⟩
      (ƛ ƛ rename S_ (rename S_ f) · ` Z · (` S Z · ` Z)) · g · x
    —→⟨ ξ-·ₗ β-ƛ ⟩
      (ƛ F.subst (F.exts (F.Z↦ g)) (rename S_ (rename S_ f)) · ` Z · (rename S_ g · ` Z)) · x
    ≡⟨ P.cong (λ f′ → (ƛ f′ · ` Z · (rename S_ g · ` Z)) · x) (F.drop-argument g f) ⟩
      (ƛ rename S_ f · ` Z · (rename S_ g · ` Z)) · x
    —→⟨ β-ƛ ⟩
      (rename S_ f [ x ]) · x · ((rename S_ g [ x ]) · x)
    ≡⟨ P.cong₂ (λ f′ g′ → f′ · x · (g′ · x)) (cancel-weaken f x) (cancel-weaken g x) ⟩
      f · x · (g · x)
    ∎

systemF : Applicative
systemF = record
  { Ty = F.Type F.∅
  ; _⇒_ = F._⇒_
  ; Tm = Closed
  ; _·_ = F._·_
  ; _—↠_ = F._—↠_
  ; done = F.done _
  ; trans = F.—↠-trans
  ; app-cong = λ h j → F.—↠-trans (F.·-congₗ h) (F.·-congᵣ j)
  ; id = F.ƛ (F.` F.Z)
  ; const = F.ƛ (F.ƛ (F.` F.S F.Z))
  ; subst = Combinators.s
  ; compose = Combinators.compose
  ; compose-β = Combinators.compose-β
  ; id-β = λ M → F.step _ F.β-ƛ (F.done M)
  ; const-β = Combinators.k-β
  ; subst-β = Combinators.s-β
  }
