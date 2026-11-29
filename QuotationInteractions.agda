module QuotationInteractions where

open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Empty using (⊥)
open import SystemF
open —↠-Reasoning
import SelfInterpreter as E
import ChurchEncoding as C
open C using (Closed; Code; Tree; leaf; fork; encode; ⌜_⌝)
open import ChurchEncoding.NoEval using (no-eval)

variable
  Δ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

-- For executable quotation an application f x is guarded as i [A ⇒ B] f x.
guard : Δ ؛ Γ ∋ E.`Id → Δ ؛ Γ ⊢ A ⇒ B → Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ B
guard {A = A} {B} i f x = (` i ∙ (A ⇒ B)) · f · x

guarded-fold : Tree → Δ ؛ Γ ∋ E.`Id → Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A ⇒ A ⇒ A → Δ ؛ Γ ⊢ A
guarded-fold leaf i z b = z
guarded-fold (fork l r) i z b = guard i (guard i b (guarded-fold l i z b)) (guarded-fold r i z b)

prequote-fold : (ρ : Rename Δ (Γ , E.`Id) Γ′) (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → rename ρ (E.`prequote (C.fold t z b))
    ≡ guarded-fold t (ρ Z) (rename ρ (E.`prequote z)) (rename ρ (E.`prequote b))
prequote-fold ρ leaf z b = refl
prequote-fold ρ (fork l r) z b rewrite prequote-fold ρ l z b | prequote-fold ρ r z b = refl

guarded-branch : Δ ؛ Γ ∋ E.`Id → Δ ؛ Γ ∋ A ⇒ A ⇒ A → Δ ؛ Γ ⊢ A ⇒ A ⇒ A
guarded-branch i b = ƛ ƛ guard (S S i) (guard (S S i) (` S S b) (` S Z)) (` Z)

fold-guards : (t : Tree) (i : Δ ؛ Γ ∋ E.`Id) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ∋ A ⇒ A ⇒ A)
  → C.fold t z (guarded-branch i b) —↠ guarded-fold t i z (` b)
fold-guards leaf i z b = done _
fold-guards (fork l r) i z b =
  begin
    C.fold (fork l r) z branch
  —↠⟨ ·-congₗ (·-congᵣ (fold-guards l i z b)) ⟩
    branch · u · C.fold r z branch
  —↠⟨ ·-congᵣ (fold-guards r i z b) ⟩
    branch · u · v
  —→⟨ ξ-·ₗ β-ƛ ⟩
    (ƛ guard (S i) (guard (S i) (` S b) (rename S_ u)) (` Z)) · v
  —→⟨ β-ƛ ⟩
    guard i (guard i (` b) (rename S_ u [ v ])) v
  ≡⟨ P.cong (λ a → guard i (guard i (` b) a) v) (C.cancel u v) ⟩
    guarded-fold (fork l r) i z (` b)
  ∎
  where
    branch = guarded-branch i b
    u = guarded-fold l i z (` b)
    v = guarded-fold r i z (` b)

-- □ A → ⊠ □ A. Traverse the Church tree with its executable quotation algebra.
-- λc i. ΛX. λz b. c [X] z (λl r. i [X ⇒ X] (i [X ⇒ X ⇒ X] b l) r)
quote-tree : Closed (Code ⇒ E.□ Code)
quote-tree = ƛ ƛ Λ ƛ ƛ ((` S S S Z ∙ ` Z) · ` S Z · guarded-branch (S S Z) Z)

quote-tree-β : (t : Tree) → quote-tree · encode t —↠ E.`quote (encode t)
quote-tree-β t =
  begin
    quote-tree · encode t
  —→⟨ β-ƛ ⟩
    under ((lift (encode t) ∙ X) · ` S Z · branch)
  ≡⟨ P.cong (λ c → under ((c ∙ X) · ` S Z · branch)) lifted ⟩
    under ((encode t ∙ X) · ` S Z · branch)
  —↠⟨ ƛ-cong (Λ-cong (ƛ-cong (ƛ-cong (C.fold-β t _ _)))) ⟩
    under (C.fold t (` S Z) branch)
  —↠⟨ ƛ-cong (Λ-cong (ƛ-cong (ƛ-cong (fold-guards t (S S Z) (` S Z) Z)))) ⟩
    under (guarded-fold t (S S Z) (` S Z) (` Z))
  ≡⟨ P.cong under (P.sym body) ⟩
    E.`quote (encode t)
  ∎
  where
    X = `_ {Δ = ∅ ,·} Z
    Bin = X ⇒ X ⇒ X
    Θ = ∅ , E.`Id , X , Bin
    under : (∅ ,·) ؛ Θ ⊢ X → Closed (E.□ Code)
    under e = ƛ Λ ƛ ƛ e
    branch = guarded-branch {Γ = Θ} (S S Z) Z

    lift : Closed Code → (∅ ,·) ؛ Θ ⊢ Code
    lift c = rename S_ (rename S_ (⊢-typeRename S_ (rename S_ c)))
    lifted : lift (encode t) ≡ encode t
    lifted = P.trans (P.cong (λ c → rename S_ (rename S_ (⊢-typeRename S_ c))) (C.rename-encode S_ t))
      (P.trans (P.cong (λ c → rename S_ (rename S_ c)) (C.weaken-type-encode t))
       (P.trans (P.cong (rename S_) (C.rename-encode S_ t)) (C.rename-encode S_ t)))

    b = C.fold {Γ = ∅ , X , Bin} t (` S Z) (` Z)
    body : rename (ext E.swapCtx) (rename E.swapCtx (E.`prequote b))
      ≡ guarded-fold {Γ = Θ} t (S S Z) (` S Z) (` Z)
    body = P.trans (P.sym (rename-∘ (ext E.swapCtx) E.swapCtx (E.`prequote b)))
      (prequote-fold (λ v → ext E.swapCtx (E.swapCtx v)) t (` S Z) (` Z))

unquote-tree : (t : Tree) → E.`unquote · (quote-tree · encode t) —↠ encode t
unquote-tree t =
  begin
    E.`unquote · (quote-tree · encode t)
  —↠⟨ ·-congᵣ (quote-tree-β t) ⟩
    E.`unquote · E.`quote (encode t)
  —↠⟨ E.`unquote-`quote (encode t) ⟩
    encode t
  ∎

-- Under a Church box we can build the syntax of an explicit unquotation.
-- Its payload still contains the application of unquote.
under-implicit : (A : Type ∅) → Closed (C.□ (E.□ A) ⇒ C.□ A)
under-implicit A = C.app-code · ⌜ E.`unquote {A = A} ⌝

under-implicit-β : ∀ {A} (m : Closed A)
  → under-implicit A · ⌜ E.`quote m ⌝ —↠ ⌜ E.`unquote · E.`quote m ⌝
under-implicit-β m = C.app-quote E.`unquote (E.`quote m)

-- □ A → ⊠ A with this law would give a Church evaluator by explicit unquotation.
no-implicit-to-explicit : ∀ {A} (f : Closed (Code ⇒ E.□ A))
  → ((m : Closed A) → f · ⌜ m ⌝ —↠ E.`quote m) → ⊥
no-implicit-to-explicit {A} f h = no-eval e λ m →
  begin
    e · ⌜ m ⌝
  —→⟨ β-ƛ ⟩
    E.`unquote · ((rename S_ f [ ⌜ m ⌝ ]) · ⌜ m ⌝)
  ≡⟨ P.cong (λ g → E.`unquote · (g · ⌜ m ⌝)) (C.cancel f ⌜ m ⌝) ⟩
    E.`unquote · (f · ⌜ m ⌝)
  —↠⟨ ·-congᵣ (h m) ⟩
    E.`unquote · E.`quote m
  —↠⟨ E.`unquote-`quote m ⟩
    m
  ∎
  where
    e : Closed (Code ⇒ A)
    e = ƛ E.`unquote · (rename S_ f · ` Z)

-- ⊠ □ A → A with exact double unquotation would also give a Church evaluator.
no-mixed-eval : ∀ {A} (f : Closed (E.□ Code ⇒ A))
  → ((m : Closed A) → f · E.`quote ⌜ m ⌝ —↠ m) → ⊥
no-mixed-eval {A} f h = no-eval e λ m →
  begin
    e · ⌜ m ⌝
  —→⟨ β-ƛ ⟩
    (rename S_ f [ ⌜ m ⌝ ]) · (quote-tree · ⌜ m ⌝)
  ≡⟨ P.cong (λ g → g · (quote-tree · ⌜ m ⌝)) (C.cancel f ⌜ m ⌝) ⟩
    f · (quote-tree · ⌜ m ⌝)
  —↠⟨ ·-congᵣ (quote-tree-β (C.term-tree m)) ⟩
    f · E.`quote ⌜ m ⌝
  —↠⟨ h m ⟩
    m
  ∎
  where
    e : Closed (Code ⇒ A)
    e = ƛ rename S_ f · (rename S_ quote-tree · ` Z)

-- For ⊠ A → □ A, type erasure supplies a separating pair. Any proposed
-- re-encoder has identical erased inputs here. Its required outputs are
-- distinct β-normal Church trees, which untyped confluence separates.
module TypeErasure where
  erase : Δ ؛ Γ ⊢ A → Tree
  erase (` x) = C.tag 0 (C.number (C.term-index x))
  erase (ƛ m) = C.tag 1 (erase m)
  erase (f · x) = C.app-tree (erase f) (erase x)
  erase (Λ m) = erase m
  erase (f ∙ T) = erase f

  at : Type ∅ → Closed E.`Id
  at T = (Λ E.`id) ∙ T

  same-explicit-input : (f : Closed (E.□ E.`Id ⇒ Code))
    → erase (f · E.`quote (at `⊥)) ≡ erase (f · E.`quote (at (`⊥ ⇒ `⊥)))
  same-explicit-input f = refl

  distinct-implicit-outputs : erase ⌜ at `⊥ ⌝ ≡ erase ⌜ at (`⊥ ⇒ `⊥) ⌝ → ⊥
  distinct-implicit-outputs ()
