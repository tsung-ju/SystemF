module SystemF.ChurchTree where

open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Bool using (Bool; false; true)
open import Data.Unit using (⊤; tt)
open import SystemF
open SystemF public using (Closed; cancel)
open —↠-Reasoning

variable
  Δ Δ′ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

-- Finite binary trees and their Church encoding ∀ X. X → (X → X → X) → X.
data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree

Code : Type Δ
Code = `∀ (` Z ⇒ (` Z ⇒ ` Z ⇒ ` Z) ⇒ ` Z)

fold : Tree → Δ ؛ Γ ⊢ A → Δ ؛ Γ ⊢ A ⇒ A ⇒ A → Δ ؛ Γ ⊢ A
fold leaf z b = z
fold (fork l r) z b = b · fold l z b · fold r z b

encode : Tree → Δ ؛ Γ ⊢ Code
encode t = Λ ƛ ƛ fold t (` S Z) (` Z)

rename-fold : (ρ : Rename Δ Γ Γ′) (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → rename ρ (fold t z b) ≡ fold t (rename ρ z) (rename ρ b)
rename-fold ρ leaf z b = refl
rename-fold ρ (fork l r) z b rewrite rename-fold ρ l z b | rename-fold ρ r z b = refl

subst-fold : (σ : Subst Δ Γ Γ′) (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → subst σ (fold t z b) ≡ fold t (subst σ z) (subst σ b)
subst-fold σ leaf z b = refl
subst-fold σ (fork l r) z b rewrite subst-fold σ l z b | subst-fold σ r z b = refl

type-subst-fold : (σ : TypeSubst Δ Δ′) (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → ⊢-typeSubst σ (fold t z b) ≡ fold t (⊢-typeSubst σ z) (⊢-typeSubst σ b)
type-subst-fold σ leaf z b = refl
type-subst-fold σ (fork l r) z b rewrite type-subst-fold σ l z b | type-subst-fold σ r z b = refl

type-rename-fold : (ρ : TypeRename Δ Δ′) (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → ⊢-typeRename ρ (fold t z b) ≡ fold t (⊢-typeRename ρ z) (⊢-typeRename ρ b)
type-rename-fold ρ leaf z b = refl
type-rename-fold ρ (fork l r) z b rewrite type-rename-fold ρ l z b | type-rename-fold ρ r z b = refl

rename-encode : (ρ : Rename Δ Γ Γ′) (t : Tree) → rename ρ (encode t) ≡ encode t
rename-encode ρ t = P.cong Λ_ (P.cong ƛ_ (P.cong ƛ_ (rename-fold _ t _ _)))

subst-encode : (σ : Subst Δ Γ Γ′) (t : Tree) → subst σ (encode t) ≡ encode t
subst-encode σ t = P.cong Λ_ (P.cong ƛ_ (P.cong ƛ_ (subst-fold _ t _ _)))

weaken-type-encode : (t : Tree) → ⊢-typeRename S_ (encode {Δ = Δ} {Γ = Γ} t) ≡ encode t
weaken-type-encode t = P.cong Λ_ (P.cong ƛ_ (P.cong ƛ_
  (P.trans (P.cong (rename _) (type-rename-fold _ t _ _)) (rename-fold _ t _ _))))

fold-β : (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → (encode t ∙ A) · z · b —↠ fold t z b
fold-β {Δ} {Γ} {A} t z b =
  begin
    (encode t ∙ A) · z · b
  —→⟨ ξ-·ₗ (ξ-·ₗ β-Λ) ⟩
    (poly-body [[ A ]]) · z · b
  ≡⟨ P.cong (λ e → (ƛ ƛ e) · z · b)
       (P.trans (P.cong (rename _) (type-subst-fold _ t _ _)) (rename-fold _ t _ _)) ⟩
    (ƛ ƛ fold t (` S Z) (` Z)) · z · b
  —→⟨ ξ-·ₗ β-ƛ ⟩
    ((ƛ fold t (` S Z) (` Z)) [ z ]) · b
  ≡⟨ P.cong (λ e → (ƛ e) · b) (subst-fold _ t _ _) ⟩
    (ƛ fold t (rename S_ z) (` Z)) · b
  —→⟨ β-ƛ ⟩
    fold t (rename S_ z) (` Z) [ b ]
  ≡⟨ subst-fold _ t _ _ ⟩
    fold t (rename S_ z [ b ]) b
  ≡⟨ P.cong (λ e → fold t e b) (cancel z b) ⟩
    fold t z b
  ∎
  where
    X = `_ {Δ = Δ ,·} Z
    poly-body : Δ ,· ؛ ctxWeaken Γ ⊢ X ⇒ (X ⇒ X ⇒ X) ⇒ X
    poly-body = ƛ ƛ fold t (` S Z) (` Z)

private
  branch-body : Δ ؛ Γ , Code , Code ⊢ Code
  branch-body = Λ ƛ ƛ (` Z · ((` S S S Z ∙ ` Z) · ` S Z · ` Z)
                           · ((` S S Z ∙ ` Z) · ` S Z · ` Z))

-- branch l r = ΛX. λz b. b (l [X] z b) (r [X] z b)
branch : Δ ؛ Γ ⊢ Code ⇒ Code ⇒ Code
branch = ƛ ƛ branch-body

branch-β : (l r : Tree) → branch {Δ = Δ} {Γ = Γ} · encode l · encode r —↠ encode (fork l r)
branch-β {Δ} {Γ} l r =
  begin
    branch · encode l · encode r
  —→⟨ ξ-·ₗ β-ƛ ⟩
    ((ƛ branch-body) [ encode l ]) · encode r
  —→⟨ β-ƛ ⟩
    body (subst σ (lift-code (rename S_ (encode l)))) (lift-code (encode r))
  ≡⟨ P.cong₂ body left right ⟩
    body (encode l) (encode r)
  —↠⟨ Λ-cong (ƛ-cong (ƛ-cong (·-congₗ (·-congᵣ (fold-β l _ _))))) ⟩
    Λ ƛ ƛ (` Z · fold l (` S Z) (` Z) · ((encode r ∙ X) · ` S Z · ` Z))
  —↠⟨ Λ-cong (ƛ-cong (ƛ-cong (·-congᵣ (fold-β r _ _)))) ⟩
    encode (fork l r)
  ∎
  where
    X = `_ {Δ = Δ ,·} Z
    Bin = X ⇒ X ⇒ X
    body : (u v : Δ ,· ؛ ctxWeaken Γ , X , Bin ⊢ Code) → Δ ؛ Γ ⊢ Code
    body u v = Λ ƛ ƛ (` Z · ((u ∙ X) · ` S Z · ` Z) · ((v ∙ X) · ` S Z · ` Z))

    lift-code : ∀ {Θ : Context Δ} → Δ ؛ Θ ⊢ Code → Δ ,· ؛ ctxWeaken Θ , X , Bin ⊢ Code
    lift-code m = rename S_ (rename S_ (⊢-typeRename S_ m))

    lift-encode : ∀ {Θ : Context Δ} (t : Tree) → lift-code {Θ} (encode t) ≡ encode t
    lift-encode t = P.trans (P.cong (λ e → rename S_ (rename S_ e)) (weaken-type-encode t))
      (P.trans (P.cong (rename S_) (rename-encode S_ t)) (rename-encode S_ t))

    σ = exts (exts (exts' (Z↦ (encode {Γ = Γ} r))))
    left : subst σ (lift-code (rename S_ (encode l))) ≡ encode l
    left = P.trans (P.cong (subst σ) (P.trans (P.cong lift-code (rename-encode S_ l)) (lift-encode l)))
      (subst-encode σ l)
    right : lift-code {Γ} (encode r) ≡ encode r
    right = lift-encode r

normal-encode : (t : Tree) → Normal (encode {Δ = Δ} {Γ = Γ} t)
normal-encode t = ′ Λ (″ ƛ (″ ƛ normal-body t))
  where
    normal-body : ∀ {Δ Γ A} (t : Tree) → Normal (fold {Δ = Δ} {Γ = Γ , A , (A ⇒ A ⇒ A)} t (` S Z) (` Z))
    normal-body leaf = ‴ ` S Z
    normal-body (fork l r) = ‴ ((″ ((″ (` Z)) · normal-body l)) · normal-body r)

-- Read the Church tree under its binders. A branch has the form b l r.
mutual
  read-tree : Δ ؛ Γ ⊢ A → Tree
  read-tree (Λ m) = read-tree m
  read-tree (ƛ m) = read-tree m
  read-tree (f · r) = fork (read-left f) (read-tree r)
  read-tree _ = leaf

  read-left : Δ ؛ Γ ⊢ A → Tree
  read-left (_ · l) = read-tree l
  read-left _ = leaf

read-encode : (t : Tree) → read-tree (encode {Δ = ∅} {Γ = ∅} t) ≡ t
read-encode leaf = refl
read-encode (fork l r) = P.cong₂ fork (read-encode l) (read-encode r)

encode-injective : (l r : Tree) → encode {Δ = ∅} {Γ = ∅} l ≡ encode r → l ≡ r
encode-injective l r h = P.trans (P.sym (read-encode l)) (P.trans (P.cong read-tree h) (read-encode r))

first : ∀ {l r l′ r′} → fork l r ≡ fork l′ r′ → l ≡ l′
first refl = refl

second : ∀ {l r l′ r′} → fork l r ≡ fork l′ r′ → r ≡ r′
second refl = refl

-- A tree with holes describes a System F operation on codes.
data Pattern (V : Set) : Set where
  slot : V → Pattern V
  lit : Tree → Pattern V
  pair : Pattern V → Pattern V → Pattern V

fill : ∀ {V} → Pattern V → (V → Tree) → Tree
fill (slot v) ρ = ρ v
fill (lit t) ρ = t
fill (pair l r) ρ = fork (fill l ρ) (fill r ρ)

emit : ∀ {V} → Pattern V → (V → Δ ؛ Γ ⊢ Code) → Δ ؛ Γ ⊢ Code
emit (slot v) ρ = ρ v
emit (lit t) ρ = encode t
emit (pair l r) ρ = branch · emit l ρ · emit r ρ

emit-subst : ∀ {V} (p : Pattern V) (σ : Subst Δ Γ Γ′) (ρ : V → Δ ؛ Γ ⊢ Code)
  (ρ′ : V → Δ ؛ Γ′ ⊢ Code) → (∀ v → subst σ (ρ v) ≡ ρ′ v) → subst σ (emit p ρ) ≡ emit p ρ′
emit-subst (slot v) σ ρ ρ′ h = h v
emit-subst (lit t) σ ρ ρ′ h = subst-encode σ t
emit-subst (pair l r) σ ρ ρ′ h = P.cong₂ (λ m n → branch · m · n)
  (emit-subst l σ ρ ρ′ h) (emit-subst r σ ρ ρ′ h)

emit-β : ∀ {V} (p : Pattern V) (ρ : V → Tree) → emit {Δ = Δ} {Γ = Γ} p (λ v → encode (ρ v)) —↠ encode (fill p ρ)
emit-β (slot v) ρ = done _
emit-β (lit t) ρ = done _
emit-β (pair l r) ρ =
  begin
    branch · emit l codes · emit r codes
  —↠⟨ ·-congₗ (·-congᵣ (emit-β l ρ)) ⟩
    branch · encode (fill l ρ) · emit r codes
  —↠⟨ ·-congᵣ (emit-β r ρ) ⟩
    branch · encode (fill l ρ) · encode (fill r ρ)
  —↠⟨ branch-β (fill l ρ) (fill r ρ) ⟩
    encode (fill (pair l r) ρ)
  ∎
  where codes = λ v → encode (ρ v)

unary : Pattern ⊤ → Closed (Code ⇒ Code)
unary p = ƛ emit p (λ _ → ` Z)

unary-β : (p : Pattern ⊤) (t : Tree) → unary p · encode t —↠ encode (fill p (λ _ → t))
unary-β p t =
  begin
    unary p · encode t
  —→⟨ β-ƛ ⟩
    emit p (λ _ → ` Z) [ encode t ]
  ≡⟨ emit-subst p _ _ _ (λ _ → refl) ⟩
    emit p (λ _ → encode t)
  —↠⟨ emit-β p (λ _ → t) ⟩
    encode (fill p (λ _ → t))
  ∎

choose : ∀ {V : Set} → V → V → Bool → V
choose l r false = l
choose l r true = r

binary : Pattern Bool → Closed (Code ⇒ Code ⇒ Code)
binary p = ƛ ƛ emit p (choose (` S Z) (` Z))

binary-β : (p : Pattern Bool) (l r : Tree) → binary p · encode l · encode r —↠ encode (fill p (choose l r))
binary-β p l r =
  begin
    binary p · encode l · encode r
  —→⟨ ξ-·ₗ β-ƛ ⟩
    ((ƛ emit p (choose (` S Z) (` Z))) [ encode l ]) · encode r
  ≡⟨ P.cong (λ m → (ƛ m) · encode r)
       (emit-subst p _ _ (choose (encode l) (` Z)) (λ { false → rename-encode S_ l ; true → refl })) ⟩
    (ƛ emit p (choose (encode l) (` Z))) · encode r
  —→⟨ β-ƛ ⟩
    emit p (choose (encode l) (` Z)) [ encode r ]
  ≡⟨ emit-subst p _ _ (λ v → encode (choose l r v)) (λ { false → subst-encode _ l ; true → refl }) ⟩
    emit p (λ v → encode (choose l r v))
  —↠⟨ emit-β p (choose l r) ⟩
    encode (fill p (choose l r))
  ∎
