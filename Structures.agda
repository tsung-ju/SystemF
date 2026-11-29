module Structures where

import Relation.Binary.Reasoning.Syntax as Reasoning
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
    -- Quotation can observe the chosen syntax for composition.
    compose : ∀ {A B C} → Tm (B ⇒ C) → Tm (A ⇒ B) → Tm (A ⇒ C)
    compose-β : ∀ {A B C} (g : Tm (B ⇒ C)) (f : Tm (A ⇒ B)) (x : Tm A)
      → compose g f · x —↠ g · (f · x)
    id-β : ∀ {A} (M : Tm A) → id · M —↠ M
    const-β : ∀ {A B} (M : Tm A) (N : Tm B) → const · M · N —↠ M
    subst-β : ∀ {A B C} (F : Tm (A ⇒ B ⇒ C)) (G : Tm (A ⇒ B)) (M : Tm A)
      → subst · F · G · M —↠ F · M · (G · M)

  ·-congₗ : ∀ {A B} {f g : Tm (A ⇒ B)} {x : Tm A} → f —↠ g → f · x —↠ g · x
  ·-congₗ h = app-cong h done

  ·-congᵣ : ∀ {A B} {f : Tm (A ⇒ B)} {x y : Tm A} → x —↠ y → f · x —↠ f · y
  ·-congᵣ h = app-cong done h

module ReductionReasoning (Λ : Applicative) where
  open Applicative Λ
  module _ {A : Ty} where
    R = _—↠_ {A}
    open Reasoning.begin-syntax R (λ x → x) public
    open Reasoning.end-syntax R done public
    infixr 2 step-—↠
    step-—↠ = Reasoning.forward R R trans
    syntax step-—↠ L tail many = L —↠⟨ many ⟩ tail

-- Programs and reduction laws for products of realisers.
record Products (Λ : Applicative) : Set₁ where
  open Applicative Λ
  infixr 8 _×_
  field
    _×_ : Ty → Ty → Ty
    pair : ∀ {A B} → Tm A → Tm B → Tm (A × B)
    pack : ∀ {A B} → Tm (A ⇒ B ⇒ A × B)
    fst : ∀ {A B} → Tm (A × B ⇒ A)
    snd : ∀ {A B} → Tm (A × B ⇒ B)
    pack-β : ∀ {A B} (m : Tm A) (n : Tm B) → pack · m · n —↠ pair m n
    fst-β : ∀ {A B} (m : Tm A) (n : Tm B) → fst · pair m n —↠ m
    snd-β : ∀ {A B} (m : Tm A) (n : Tm B) → snd · pair m n —↠ n

-- Both modalities distinguish source terms of the same type and can quote application.
record Quotation (Λ : Applicative) : Set₁ where
  open Applicative Λ
  field
    Box : Ty → Ty
    ⌜_⌝ : ∀ {A} → Tm A → Tm (Box A)
    quote-injective : ∀ {A} (M N : Tm A) → ⌜ M ⌝ ≡ ⌜ N ⌝ → M ≡ N
    app-code : ∀ {A B} → Tm (Box (A ⇒ B) ⇒ Box A ⇒ Box B)
    app-quote : ∀ {A B} (M : Tm (A ⇒ B)) (N : Tm A)
      → app-code · ⌜ M ⌝ · ⌜ N ⌝ —↠ ⌜ M · N ⌝

-- Explicit quotation also supports evaluation and duplication.
record ExplicitQuotation (Λ : Applicative) : Set₁ where
  open Applicative Λ
  field quotation : Quotation Λ
  open Quotation quotation public
  field
    eval-code : ∀ {A} → Tm (Box A ⇒ A)
    dup-code : ∀ {A} → Tm (Box A ⇒ Box (Box A))
    eval-quote : ∀ {A} (M : Tm A) → eval-code · ⌜ M ⌝ —↠ M
    dup-quote : ∀ {A} (M : Tm A) → dup-code · ⌜ M ⌝ —↠ ⌜ ⌜ M ⌝ ⌝

-- An intensional fixed point and a tracker for constructing its quotation.
record IntensionalFixedPoints {Λ : Applicative} (Q : Quotation Λ) : Set₁ where
  open Applicative Λ
  open Quotation Q
  field
    gfix : ∀ {A} → Tm (Box A ⇒ A) → Tm A
    unfold : ∀ {A} (f : Tm (Box A ⇒ A)) → gfix f —↠ f · ⌜ gfix f ⌝
    igfix : ∀ A → Tm (Box (Box A ⇒ A) ⇒ Box A)
    igfix-quote : ∀ {A} (f : Tm (Box A ⇒ A)) → igfix A · ⌜ f ⌝ —↠ ⌜ gfix f ⌝

-- Interactions between two possibly different representations of code.
record QuotationConversions {Λ : Applicative} (E I : Quotation Λ) : Set₁ where
  open Applicative Λ
  module E = Quotation E
  module I = Quotation I
  field
    forget : ∀ {A} → Tm (E.Box A ⇒ I.Box A)
    box-code : ∀ A → Tm (I.Box A ⇒ E.Box (I.Box A))
    code-box : ∀ A → Tm (I.Box A ⇒ I.Box (E.Box A))
    forget-quote : ∀ {A} (m : Tm A) → forget · E.⌜ m ⌝ —↠ I.⌜ m ⌝
    box-code-quote : ∀ {A} (m : Tm A) → box-code A · I.⌜ m ⌝ —↠ E.⌜ I.⌜ m ⌝ ⌝
    code-box-quote : ∀ {A} (m : Tm A) → code-box A · I.⌜ m ⌝ —↠ I.⌜ E.⌜ m ⌝ ⌝

-- The reverse swap keeps evaluation inside the quoted program.
module InteractionPrograms {Λ : Applicative} (explicit : ExplicitQuotation Λ) (implicit : Quotation Λ)
  (conversions : QuotationConversions (ExplicitQuotation.quotation explicit) implicit) where
  open Applicative Λ
  private
    module E = ExplicitQuotation explicit
    module I = Quotation implicit
    module C = QuotationConversions conversions
    open ReductionReasoning Λ
    variable A : Ty

  unquote-under-code : ∀ A → Tm (I.Box (E.Box A) ⇒ I.Box A)
  unquote-under-code A = I.app-code · I.⌜ E.eval-code {A} ⌝

  swap-⊠□ : ∀ A → Tm (E.Box (I.Box A) ⇒ I.Box (E.Box A))
  swap-⊠□ A = compose (C.code-box A) E.eval-code

  defer-unquote : ∀ A → Tm (I.Box (E.Box A) ⇒ E.Box (I.Box A))
  defer-unquote A = compose (C.box-code A) (unquote-under-code A)

  -- For arbitrary P : ⊠ A, generate the application of unquote inside □.
  unquote-under-code-β : (P : Tm (E.Box A))
    → unquote-under-code A · I.⌜ P ⌝ —↠ I.⌜ E.eval-code · P ⌝
  unquote-under-code-β P = I.app-quote E.eval-code P

  unquote-payload : (P : Tm (E.Box A)) (M : Tm A) → P —↠ E.⌜ M ⌝ → E.eval-code · P —↠ M
  unquote-payload P M h =
    begin
      E.eval-code · P
    —↠⟨ ·-congᵣ h ⟩
      E.eval-code · E.⌜ M ⌝
    —↠⟨ E.eval-quote M ⟩
      M
    ∎

  -- Both layers may compute before the swap reaches the canonical quotation.
  swap-⊠□-reduces : (M : Tm A) {q : Tm (E.Box (I.Box A))} {c : Tm (I.Box A)}
    → q —↠ E.⌜ c ⌝ → c —↠ I.⌜ M ⌝ → swap-⊠□ A · q —↠ I.⌜ E.⌜ M ⌝ ⌝
  swap-⊠□-reduces {A} M {q} {c} outer inner =
    begin
      swap-⊠□ A · q
    —↠⟨ compose-β (C.code-box A) E.eval-code q ⟩
      C.code-box A · (E.eval-code · q)
    —↠⟨ ·-congᵣ (unquote-payload q c outer) ⟩
      C.code-box A · c
    —↠⟨ ·-congᵣ inner ⟩
      C.code-box A · I.⌜ M ⌝
    —↠⟨ C.code-box-quote M ⟩
      I.⌜ E.⌜ M ⌝ ⌝
    ∎

  swap-⊠□-β : (M : Tm A) → swap-⊠□ A · E.⌜ I.⌜ M ⌝ ⌝ —↠ I.⌜ E.⌜ M ⌝ ⌝
  swap-⊠□-β M = swap-⊠□-reduces M done done

  -- For an arbitrary quoted program P, keep its unquotation inside the generated code.
  defer-unquote-β : (P : Tm (E.Box A)) → defer-unquote A · I.⌜ P ⌝ —↠ E.⌜ I.⌜ E.eval-code · P ⌝ ⌝
  defer-unquote-β {A} P =
    begin
      defer-unquote A · I.⌜ P ⌝
    —↠⟨ compose-β (C.box-code A) (unquote-under-code A) I.⌜ P ⌝ ⟩
      C.box-code A · (unquote-under-code A · I.⌜ P ⌝)
    —↠⟨ ·-congᵣ (unquote-under-code-β P) ⟩
      C.box-code A · I.⌜ E.eval-code · P ⌝
    —↠⟨ C.box-code-quote (E.eval-code · P) ⟩
      E.⌜ I.⌜ E.eval-code · P ⌝ ⌝
    ∎

-- With a shared code representation both mixed quotations are duplication.
shared-quotation : ∀ {Λ} (E : ExplicitQuotation Λ)
  → QuotationConversions (ExplicitQuotation.quotation E) (ExplicitQuotation.quotation E)
shared-quotation {Λ} E = record
  { forget = id; box-code = λ _ → dup-code; code-box = λ _ → dup-code
  ; forget-quote = λ m → id-β ⌜ m ⌝; box-code-quote = dup-quote; code-box-quote = dup-quote }
  where
    open Applicative Λ
    open ExplicitQuotation E
