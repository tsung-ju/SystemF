module CombinedQuotation.Interactions where

open import Structures using (ExplicitQuotation; QuotationConversions; module InteractionPrograms)

open import SystemF
open —↠-Reasoning
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; trans)
open import Data.Empty using (⊥)
import Data.Product as P
import SystemF.Product as Pair
import SelfInterpreter as E
import ChurchEncoding as C
open C using (Tree; leaf; fork; Code; encode; ⌜_⌝; □_)
open import ChurchEncoding.NoEval using (no-eval)
import CombinedQuotation as Q
open Q using (⊠_)
open Q public using (forget; forget-quote)
open import CombinedQuotation.Programs
import CombinedQuotation.Guard as Guard
import CombinedQuotation.Pair as QuotedPair

variable A : Type ∅

-- □ A → ⊠ □ A. Both fields quote the Church code itself.
box-code-expr : Expr ε (tree ⇛ term (⊠ Code))
box-code-expr = lam (Q.construct (Q.tree-quote ∙ˢ x₀) (Q.quote-tree-code ∙ˢ x₀))

box-code : (A : Type ∅) → Closed (□ A ⇒ ⊠ (□ A))
box-code A = program box-code-expr

box-code-β : (A : Type ∅) (t : Tree) → box-code A · encode t —↠ Q.`quote (encode t)
box-code-β A t =
  begin
    box-code A · encode t
  —↠⟨ correct box-code-expr (done (encode t)) ⟩
    Pair.pack · E.`quote (encode t) · ⌜ encode t ⌝
  —↠⟨ Pair.pack-β (E.`quote (encode t)) ⌜ encode t ⌝ ⟩
    Q.`quote (encode t)
  ∎

-- □ A → □ ⊠ A. Build the syntax of the combined quotation beneath the Church box.
code-box : (A : Type ∅) → Closed (□ A ⇒ □ (⊠ A))
code-box A = program (lam (Q.quote-syntax A x₀))

code-box-β : (M : Closed A) → code-box A · ⌜ M ⌝ —↠ ⌜ Q.`quote M ⌝
code-box-β {A} M =
  begin
    code-box A · ⌜ M ⌝
  —↠⟨ correct (lam (Q.quote-syntax A x₀)) (done ⌜ M ⌝) ⟩
    encode (denote (lam (Q.quote-syntax A x₀)) (C.term-tree M))
  ≡⟨ cong encode (Q.quote-syntax-correct M) ⟩
    ⌜ Q.`quote M ⌝
  ∎

conversions : QuotationConversions (ExplicitQuotation.quotation Q.explicitQuotation) C.quotation
conversions = record
  { forget = Q.forget; box-code = box-code; code-box = code-box
  ; forget-quote = Q.forget-quote
  ; box-code-quote = λ {A} m → box-code-β A (C.term-tree m)
  ; code-box-quote = code-box-β }

open InteractionPrograms Q.explicitQuotation C.quotation conversions public
  using (unquote-under-code; unquote-under-code-β; unquote-payload; swap-⊠□; swap-⊠□-reduces; swap-⊠□-β;
         defer-unquote; defer-unquote-β)

-- □ ⊠ A → □ A on canonical quotations. Read the second field of the
-- quoted pair, then read the tree represented by its Church-encoded body.
private
  -- At an application, save its decoded argument in the second field.
  -- This lets (b l) r recover l from the inner application and r from the outer one.
  read-body : Expr ε (tree ⇛ (tree ⊗ tree))
  read-body = Guard.tag-fold (tuple (lit leaf) (lit leaf)) algebra
    where
      algebra : Expr ε (Guard.Algebra (tree ⊗ tree))
      algebra = lam (lam₂ (lam₂ (tuple
        (Guard.case-leaf (v (s (s (s (s z))))) (lit leaf) (node (second x₁) (first x₀)))
        (first x₀))))

  read-body-correct : (t : Tree) → P.proj₁ (denote read-body (C.body-tree t)) ≡ t
  read-body-correct leaf = refl
  read-body-correct (fork l r) = cong₂ fork (read-body-correct l) (read-body-correct r)

  -- In the syntax of ΛR. λk. k a b this path selects b.
  -- In the syntax of ΛX. λz. λb. e the same path selects e.
  last-child : Expr G tree → Expr G tree
  last-child t = right (right (right (right (right t))))
    where open Guard using (right)

  read-box-expr : Expr ε (tree ⇛ tree)
  read-box-expr = lam (first (global read-body ∙ˢ last-child (last-child x₀)))

  read-box-correct : (M : Closed A) → denote read-box-expr (C.term-tree (Q.`quote M)) ≡ C.term-tree M
  read-box-correct M =
    trans (cong (denote read-box-expr) (QuotedPair.pair-tree (E.`quote M) ⌜ M ⌝))
      (trans (cong (λ b → P.proj₁ (denote read-body b)) (C.body-syntax (C.term-tree M)))
        (read-body-correct (C.term-tree M)))

read-box : (A : Type ∅) → Closed (□ (⊠ A) ⇒ □ A)
read-box A = program read-box-expr

read-box-β : (M : Closed A) → read-box A · ⌜ Q.`quote M ⌝ —↠ ⌜ M ⌝
read-box-β {A} M =
  begin
    read-box A · ⌜ Q.`quote M ⌝
  —↠⟨ correct read-box-expr (done ⌜ Q.`quote M ⌝) ⟩
    encode (denote read-box-expr (C.term-tree (Q.`quote M)))
  ≡⟨ cong encode (read-box-correct M) ⟩
    ⌜ M ⌝
  ∎

read-code-box : (M : Closed A) → read-box A · (code-box A · ⌜ M ⌝) —↠ ⌜ M ⌝
read-code-box {A} M =
  begin
    read-box A · (code-box A · ⌜ M ⌝)
  —↠⟨ ·-congᵣ (code-box-β M) ⟩
    read-box A · ⌜ Q.`quote M ⌝
  —↠⟨ read-box-β M ⟩
    ⌜ M ⌝
  ∎

private
  import SystemF.Applicative as Applicative
  open Applicative.Combinators using (compose; compose-β)

  no-eval-through : ∀ {A B} (f : Closed (Code ⇒ B)) (g : Closed (B ⇒ A))
    → ((M : Closed A) → g · (f · ⌜ M ⌝) —↠ M) → ⊥
  no-eval-through f g h = no-eval (compose g f) λ M → —↠-trans (compose-β g f ⌜ M ⌝) (h M)

swap-□⊠ : (A : Type ∅) → Closed (□ (⊠ A) ⇒ ⊠ (□ A))
swap-□⊠ A = compose (box-code A) (read-box A)

swap-□⊠-β : (M : Closed A) → swap-□⊠ A · ⌜ Q.`quote M ⌝ —↠ Q.`quote ⌜ M ⌝
swap-□⊠-β {A} M =
  begin
    swap-□⊠ A · ⌜ Q.`quote M ⌝
  —↠⟨ compose-β (box-code A) (read-box A) ⌜ Q.`quote M ⌝ ⟩
    box-code A · (read-box A · ⌜ Q.`quote M ⌝)
  —↠⟨ ·-congᵣ (read-box-β M) ⟩
    box-code A · ⌜ M ⌝
  —↠⟨ box-code-β A (C.term-tree M) ⟩
    Q.`quote ⌜ M ⌝
  ∎

-- P = (λx. Q(M)) id. The discarded argument is the subtree inspected by read-box.
module InnerRedex {A : Type ∅} (M : Closed A) where
  P : Closed (⊠ A)
  P = (ƛ rename S_ (Q.`quote M)) · E.`id

  payload-β : P —↠ Q.`quote M
  payload-β =
    begin
      P
    —→⟨ β-ƛ ⟩
      rename S_ (Q.`quote M) [ E.`id ]
    ≡⟨ cancel (Q.`quote M) E.`id ⟩
      Q.`quote M
    ∎

  read-β : read-box A · ⌜ P ⌝ —↠ encode leaf
  read-β = correct read-box-expr (done ⌜ P ⌝)

  swap-β : swap-□⊠ A · ⌜ P ⌝ —↠ Q.`quote (encode leaf)
  swap-β =
    begin
      swap-□⊠ A · ⌜ P ⌝
    —↠⟨ compose-β (box-code A) (read-box A) ⌜ P ⌝ ⟩
      box-code A · (read-box A · ⌜ P ⌝)
    —↠⟨ ·-congᵣ read-β ⟩
      box-code A · encode leaf
    —↠⟨ box-code-β A leaf ⟩
      Q.`quote (encode leaf)
    ∎

-- A reverse of forget on quotations would evaluate arbitrary Church code.
no-implicit-to-explicit : (f : Closed (□ A ⇒ ⊠ A))
  → ((M : Closed A) → f · ⌜ M ⌝ —↠ Q.`quote M) → ⊥
no-implicit-to-explicit f h = no-eval-through f Q.`unquote λ M → unquote-payload (f · ⌜ M ⌝) M (h M)

no-mixed-eval : (f : Closed (⊠ (□ A) ⇒ A))
  → ((M : Closed A) → f · Q.`quote ⌜ M ⌝ —↠ M) → ⊥
no-mixed-eval {A} f h = no-eval-through (box-code A) f λ M →
  begin
    f · (box-code A · ⌜ M ⌝)
  —↠⟨ ·-congᵣ (box-code-β A (C.term-tree M)) ⟩
    f · Q.`quote ⌜ M ⌝
  —↠⟨ h M ⟩
    M
  ∎
