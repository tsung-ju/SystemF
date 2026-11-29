module Structures where

open import Relation.Binary.PropositionalEquality using (_≡_)

-- Ordinary typed application and bracket abstraction in the target.
record Applicative : Set₁ where
  infixr 7 _⇒_
  infixl 9 _·_
  infix 4 _—↠_
  field
    Ty : Set
    _⇒_ : Ty → Ty → Ty
    Tm : Ty → Set
    _·_ : ∀ {A B} → Tm (A ⇒ B) → Tm A → Tm B
    _—↠_ : ∀ {A} → Tm A → Tm A → Set
    done : ∀ {A} {M : Tm A} → M —↠ M
    trans : ∀ {A} {L M N : Tm A} → L —↠ M → M —↠ N → L —↠ N
    app-cong : ∀ {A B} {F G : Tm (A ⇒ B)} {M N : Tm A}
      → F —↠ G → M —↠ N → F · M —↠ G · N
    id : ∀ {A} → Tm (A ⇒ A)
    const : ∀ {A B} → Tm (A ⇒ B ⇒ A)
    subst : ∀ {A B C} → Tm ((A ⇒ B ⇒ C) ⇒ (A ⇒ B) ⇒ A ⇒ C)
    id-β : ∀ {A} (M : Tm A) → id · M —↠ M
    const-β : ∀ {A B} (M : Tm A) (N : Tm B) → const · M · N —↠ M
    subst-β : ∀ {A B C} (F : Tm (A ⇒ B ⇒ C)) (G : Tm (A ⇒ B)) (M : Tm A)
      → subst · F · G · M —↠ F · M · (G · M)

-- The entire modal interface. Quotation is an operation on target terms.
-- The other three operations are programs in the target.
record Encoding (Λ : Applicative) : Set₁ where
  open Applicative Λ
  field
    Box : Ty → Ty
    ⌜_⌝ : ∀ {A} → Tm A → Tm (Box A)
    eval-code : ∀ {A} → Tm (Box A ⇒ A)
    dup-code : ∀ {A} → Tm (Box A ⇒ Box (Box A))
    app-code : ∀ {A B} → Tm (Box (A ⇒ B) ⇒ Box A ⇒ Box B)
    eval-quote : ∀ {A} (M : Tm A) → eval-code · ⌜ M ⌝ —↠ M
    dup-quote : ∀ {A} (M : Tm A) → dup-code · ⌜ M ⌝ —↠ ⌜ ⌜ M ⌝ ⌝
    app-quote : ∀ {A B} (M : Tm (A ⇒ B)) (N : Tm A)
      → app-code · ⌜ M ⌝ · ⌜ N ⌝ —↠ ⌜ M · N ⌝

-- If one quotation reduces to another, their inputs are equal.
-- Taking zero steps gives injectivity of the quotation function.
QuoteReductionImpliesEquality : ∀ {Λ} → Encoding Λ → Set
QuoteReductionImpliesEquality {Λ} E = ∀ {A} (M N : Tm A) → ⌜ M ⌝ —↠ ⌜ N ⌝ → M ≡ N
  where
    open Applicative Λ
    open Encoding E
