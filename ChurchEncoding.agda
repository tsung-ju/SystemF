module ChurchEncoding where

-- Intensional fixed points for closed System F terms, following
-- https://github.com/L-TChen/ModalTypeTheory/blob/a4d3cf67236716fa324daa3e5a929f38a33c39e9/src/SystemT/GodelNumbering.agda

open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; false; true)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥-elim)
import Data.Product as Product
open import SystemF
open —↠-Reasoning

variable
  Δ Δ′ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

-- A single System F type of codes, independent of the type being quoted.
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

cancel : (M : Δ ؛ Γ ⊢ A) (N : Δ ؛ Γ ⊢ B) → rename S_ M [ N ] ≡ M
cancel M N = P.trans (P.sym (subst-∘ (Z↦ N) S_ M)) (subst-` M)

fold-β : (t : Tree) (z : Δ ؛ Γ ⊢ A) (b : Δ ؛ Γ ⊢ A ⇒ A ⇒ A)
  → (encode t ∙ A) · z · b —↠ fold t z b
fold-β {A = A} t z b =
  _ —→⟨ ξ-·ₗ (ξ-·ₗ β-Λ) ⟩
  _ ≡⟨ P.cong (λ e → (ƛ ƛ e) · z · b)
       (P.trans (P.cong (rename _) (type-subst-fold _ t _ _)) (rename-fold _ t _ _)) ⟩
  _ —→⟨ ξ-·ₗ β-ƛ ⟩
  _ ≡⟨ P.cong (λ e → (ƛ e) · b) (subst-fold _ t _ _) ⟩
  _ —→⟨ β-ƛ ⟩
  _ ≡⟨ subst-fold _ t _ _ ⟩
  _ ≡⟨ P.cong (λ e → fold t e b) (cancel z b) ⟩
  _ ∎

-- branch l r = ΛX. λz b. b (l [X] z b) (r [X] z b)
branch : Δ ؛ Γ ⊢ Code ⇒ Code ⇒ Code
branch = ƛ ƛ Λ ƛ ƛ (` Z · ((` S S S Z ∙ ` Z) · ` S Z · ` Z)
                          · ((` S S Z ∙ ` Z) · ` S Z · ` Z))

branch-β : (l r : Tree) → branch {Δ = Δ} {Γ = Γ} · encode l · encode r —↠ encode (fork l r)
branch-β {Δ} {Γ} l r =
  _ —→⟨ ξ-·ₗ β-ƛ ⟩ _ —→⟨ β-ƛ ⟩
  _ ≡⟨ P.cong₂ body left right ⟩
  _ —↠⟨ Λ-cong (ƛ-cong (ƛ-cong (·-congₗ (·-congᵣ (fold-β l _ _))))) ⟩
  _ —↠⟨ Λ-cong (ƛ-cong (ƛ-cong (·-congᵣ (fold-β r _ _)))) ⟩ _ ∎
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

-- Gödel syntax includes de Bruijn indices, lambda domains and type arguments.
number : ℕ → Tree
number zero = leaf
number (suc n) = fork leaf (number n)

tag : ℕ → Tree → Tree
tag n = fork (number n)

type-index : Δ ∋· → ℕ
type-index Z = zero
type-index (S x) = suc (type-index x)

term-index : Δ ؛ Γ ∋ A → ℕ
term-index Z = zero
term-index (S x) = suc (term-index x)

type-tree : Type Δ → Tree
type-tree (` x) = tag 0 (number (type-index x))
type-tree (A ⇒ B) = tag 1 (fork (type-tree A) (type-tree B))
type-tree `⊥ = tag 2 leaf
type-tree (`∀ A) = tag 3 (type-tree A)

app-tree : Tree → Tree → Tree
app-tree f x = tag 2 (fork f x)

term-tree : Δ ؛ Γ ⊢ A → Tree
term-tree (` x) = tag 0 (number (term-index x))
term-tree (ƛ_ {A = A} m) = tag 1 (fork (type-tree A) (term-tree m))
term-tree (f · x) = app-tree (term-tree f) (term-tree x)
term-tree (Λ m) = tag 3 (term-tree m)
term-tree (f ∙ B) = tag 4 (fork (term-tree f) (type-tree B))

Closed : Type ∅ → Set
Closed = _؛_⊢_ ∅ ∅

⌜_⌝ : ∀ {A} → Closed A → Closed Code
⌜ m ⌝ = encode (term-tree m)

normal-encode : (t : Tree) → Normal (encode {Δ = Δ} {Γ = Γ} t)
normal-encode t = ′ Λ (″ ƛ (″ ƛ normal-body t))
  where
    normal-body : ∀ {Δ Γ A} (t : Tree) → Normal (fold {Δ = Δ} {Γ = Γ , A , (A ⇒ A ⇒ A)} t (` S Z) (` Z))
    normal-body leaf = ‴ ` S Z
    normal-body (fork l r) = ‴ ((″ ((″ (` Z)) · normal-body l)) · normal-body r)

module Quotation where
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

  first : ∀ {l r l′ r′} → fork l r ≡ fork l′ r′ → l ≡ l′
  first refl = refl

  second : ∀ {l r l′ r′} → fork l r ≡ fork l′ r′ → r ≡ r′
  second refl = refl

  number-injective : (m n : ℕ) → number m ≡ number n → m ≡ n
  number-injective zero zero h = refl
  number-injective zero (suc n) ()
  number-injective (suc m) zero ()
  number-injective (suc m) (suc n) h = P.cong suc (number-injective m n (second h))

  predecessor : ∀ {m n} → suc m ≡ suc n → m ≡ n
  predecessor refl = refl

  type-index-injective : (x y : Δ ∋·) → type-index x ≡ type-index y → x ≡ y
  type-index-injective Z Z h = refl
  type-index-injective Z (S y) ()
  type-index-injective (S x) Z ()
  type-index-injective (S x) (S y) h = P.cong S_ (type-index-injective x y (predecessor h))

  type-tree-injective : (A B : Type Δ) → type-tree A ≡ type-tree B → A ≡ B
  type-tree-injective (` x) (` y) h = P.cong `_ (type-index-injective x y (number-injective _ _ (second h)))
  type-tree-injective (A ⇒ B) (C ⇒ D) h = P.cong₂ _⇒_
    (type-tree-injective A C (first (second h))) (type-tree-injective B D (second (second h)))
  type-tree-injective `⊥ `⊥ h = refl
  type-tree-injective (`∀ A) (`∀ B) h = P.cong `∀_ (type-tree-injective A B (second h))
  type-tree-injective (` _) (_ ⇒ _) ()
  type-tree-injective (` _) `⊥ ()
  type-tree-injective (` _) (`∀ _) ()
  type-tree-injective (_ ⇒ _) (` _) ()
  type-tree-injective (_ ⇒ _) `⊥ ()
  type-tree-injective (_ ⇒ _) (`∀ _) ()
  type-tree-injective `⊥ (` _) ()
  type-tree-injective `⊥ (_ ⇒ _) ()
  type-tree-injective `⊥ (`∀ _) ()
  type-tree-injective (`∀ _) (` _) ()
  type-tree-injective (`∀ _) (_ ⇒ _) ()
  type-tree-injective (`∀ _) `⊥ ()

  -- The result type of a subterm is initially unknown when comparing
  -- applications. Recover its type together with the intrinsically typed term.
  pack : Δ ؛ Γ ⊢ A → Product.Σ (Type Δ) (Δ ؛ Γ ⊢_)
  pack {A = A} m = A Product., m

  variable-injective : (x : Δ ؛ Γ ∋ A) (y : Δ ؛ Γ ∋ B)
    → term-index x ≡ term-index y → pack (` x) ≡ pack (` y)
  variable-injective Z Z h = refl
  variable-injective Z (S y) ()
  variable-injective (S x) Z ()
  variable-injective (S x) (S y) h with variable-injective x y (predecessor h)
  ... | refl = refl

  term-tree-injective : (m : Δ ؛ Γ ⊢ A) (n : Δ ؛ Γ ⊢ B) → term-tree m ≡ term-tree n → pack m ≡ pack n
  term-tree-injective (` x) (` y) h = variable-injective x y (number-injective _ _ (second h))
  term-tree-injective (ƛ_ {A = A} m) (ƛ_ {A = B} n) h with type-tree-injective A B (first (second h))
  ... | refl with term-tree-injective m n (second (second h))
  ...   | refl = refl
  term-tree-injective (f · x) (g · y) h with term-tree-injective f g (first (second h))
  ... | refl with term-tree-injective x y (second (second h))
  ...   | refl = refl
  term-tree-injective (Λ m) (Λ n) h with term-tree-injective m n (second h)
  ... | refl = refl
  term-tree-injective (f ∙ A) (g ∙ B) h with term-tree-injective f g (first (second h)) | type-tree-injective A B (second (second h))
  ... | refl | refl = refl
  term-tree-injective (` _) (ƛ _) ()
  term-tree-injective (` _) (_ · _) ()
  term-tree-injective (` _) (Λ _) ()
  term-tree-injective (` _) (_ ∙ _) ()
  term-tree-injective (ƛ _) (` _) ()
  term-tree-injective (ƛ _) (_ · _) ()
  term-tree-injective (ƛ _) (Λ _) ()
  term-tree-injective (ƛ _) (_ ∙ _) ()
  term-tree-injective (_ · _) (` _) ()
  term-tree-injective (_ · _) (ƛ _) ()
  term-tree-injective (_ · _) (Λ _) ()
  term-tree-injective (_ · _) (_ ∙ _) ()
  term-tree-injective (Λ _) (` _) ()
  term-tree-injective (Λ _) (ƛ _) ()
  term-tree-injective (Λ _) (_ · _) ()
  term-tree-injective (Λ _) (_ ∙ _) ()
  term-tree-injective (_ ∙ _) (` _) ()
  term-tree-injective (_ ∙ _) (ƛ _) ()
  term-tree-injective (_ ∙ _) (_ · _) ()
  term-tree-injective (_ ∙ _) (Λ _) ()

  unpack : {m n : Δ ؛ Γ ⊢ A} → pack m ≡ pack n → m ≡ n
  unpack refl = refl

  quoted-term-injective : ∀ {A B} (m : Closed A) (n : Closed B) → ⌜ m ⌝ ≡ ⌜ n ⌝ → pack m ≡ pack n
  quoted-term-injective m n h = term-tree-injective m n
    (P.trans (P.sym (read-encode (term-tree m))) (P.trans (P.cong read-tree h) (read-encode (term-tree n))))

quote-injective : ∀ {A} (m n : Closed A) → ⌜ m ⌝ ≡ ⌜ n ⌝ → m ≡ n
quote-injective m n h = unpack (quoted-term-injective m n h)
  where open Quotation

quote-reduction-injective : ∀ {A} (m n : Closed A) → ⌜ m ⌝ —↠ ⌜ n ⌝ → m ≡ n
quote-reduction-injective m n steps = quote-injective m n (normal-reduct (normal-encode (term-tree m)) steps)
  where
    normal-reduct : {u v : Closed Code} → Normal u → u —↠ v → u ≡ v
    normal-reduct nf (done _) = refl
    normal-reduct nf (step _ s _) = ⊥-elim (normal-soundness nf (_ Product., s))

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
emit-β (pair l r) ρ = _ —↠⟨ ·-congₗ (·-congᵣ (emit-β l ρ)) ⟩ _ —↠⟨ ·-congᵣ (emit-β r ρ) ⟩ branch-β _ _

unary : Pattern ⊤ → Closed (Code ⇒ Code)
unary p = ƛ emit p (λ _ → ` Z)

unary-β : (p : Pattern ⊤) (t : Tree) → unary p · encode t —↠ encode (fill p (λ _ → t))
unary-β p t = _ —→⟨ β-ƛ ⟩ _ ≡⟨ emit-subst p _ _ _ (λ _ → refl) ⟩ emit-β p _

choose : ∀ {V : Set} → V → V → Bool → V
choose l r false = l
choose l r true = r

binary : Pattern Bool → Closed (Code ⇒ Code ⇒ Code)
binary p = ƛ ƛ emit p (choose (` S Z) (` Z))

binary-β : (p : Pattern Bool) (l r : Tree) → binary p · encode l · encode r —↠ encode (fill p (choose l r))
binary-β p l r =
  _ —→⟨ ξ-·ₗ β-ƛ ⟩
  _ ≡⟨ P.cong (λ m → (ƛ m) · encode r)
       (emit-subst p _ _ (choose (encode l) (` Z)) (λ { false → rename-encode S_ l ; true → refl })) ⟩
  _ —→⟨ β-ƛ ⟩
  _ ≡⟨ emit-subst p _ _ (λ v → encode (choose l r v)) (λ { false → subst-encode _ l ; true → refl }) ⟩
  emit-β p (choose l r)

app-pattern : ∀ {V} → Pattern V → Pattern V → Pattern V
app-pattern l r = pair (lit (number 2)) (pair l r)

app-code : Closed (Code ⇒ Code ⇒ Code)
app-code = binary (app-pattern (slot false) (slot true))

app-quote : ∀ {A B} (f : Closed (A ⇒ B)) (m : Closed A) → app-code · ⌜ f ⌝ · ⌜ m ⌝ —↠ ⌜ f · m ⌝
app-quote f m = binary-β (app-pattern (slot false) (slot true)) (term-tree f) (term-tree m)

-- The syntax of ΛX. λz b. fold t z b has a fixed outer wrapper.
wrap : Pattern ⊤
wrap = pair (lit (number 3))
  (pair (lit (number 1)) (pair (lit (type-tree X))
    (pair (lit (number 1)) (pair (lit (type-tree (X ⇒ X ⇒ X))) (slot tt)))))
  where X = `_ {Δ = ∅ ,·} Z

var-tree : ℕ → Tree
var-tree n = tag 0 (number n)

body-branch : Pattern Bool
body-branch = app-pattern (app-pattern (lit (var-tree 0)) (slot false)) (slot true)

body-tree : Tree → Tree
body-tree leaf = var-tree 1
body-tree (fork l r) = fill body-branch (choose (body-tree l) (body-tree r))

body-syntax : (t : Tree) → term-tree (fold {Δ = ∅ ,·} {Γ = ∅ , ` Z , (` Z ⇒ ` Z ⇒ ` Z)} t (` S Z) (` Z)) ≡ body-tree t
body-syntax leaf = refl
body-syntax (fork l r) rewrite body-syntax l | body-syntax r = refl

-- Fold a code to the syntax of its body, then add its three binders.
quote-code : Closed (Code ⇒ Code)
quote-code = ƛ rename S_ (unary wrap) · ((` Z ∙ Code) · rename S_ (encode (var-tree 1)) · rename S_ (binary body-branch))

body-β : (t : Tree) → fold t (encode (var-tree 1)) (binary body-branch) —↠ encode (body-tree t)
body-β leaf = done _
body-β (fork l r) = _ —↠⟨ ·-congₗ (·-congᵣ (body-β l)) ⟩ _ —↠⟨ ·-congᵣ (body-β r) ⟩ binary-β body-branch _ _

quote-encode : (t : Tree) → quote-code · encode t —↠ ⌜ encode t ⌝
quote-encode t =
  _ —→⟨ β-ƛ ⟩
  _ ≡⟨ P.cong₂ _·_ (cancel (unary wrap) (encode t))
       (P.cong₂ (λ z b → (encode t ∙ Code) · z · b)
         (cancel (encode (var-tree 1)) (encode t)) (cancel (binary body-branch) (encode t))) ⟩
  _ —↠⟨ ·-congᵣ (fold-β t _ _) ⟩
  _ —↠⟨ ·-congᵣ (body-β t) ⟩
  _ —↠⟨ unary-β wrap (body-tree t) ⟩
  _ ≡⟨ P.cong (λ b → encode (fill wrap (λ _ → b))) (P.sym (body-syntax t)) ⟩ _ ∎

quote-quote : ∀ {A} (m : Closed A) → quote-code · ⌜ m ⌝ —↠ ⌜ ⌜ m ⌝ ⌝
quote-quote m = quote-encode (term-tree m)

-- The diagonal used in SystemT.GodelNumbering works at this single code type.
-- diag ⌜g⌝ —↠ ⌜g ⌜g⌝⌝
diag : Closed (Code ⇒ Code)
diag = ƛ rename S_ app-code · ` Z · (rename S_ quote-code · ` Z)

diag-quote : ∀ {A} (g : Closed (Code ⇒ A)) → diag · ⌜ g ⌝ —↠ ⌜ g · ⌜ g ⌝ ⌝
diag-quote g =
  _ —→⟨ β-ƛ ⟩
  _ ≡⟨ P.cong₂ (λ a q → a · ⌜ g ⌝ · (q · ⌜ g ⌝)) (cancel app-code ⌜ g ⌝) (cancel quote-code ⌜ g ⌝) ⟩
  _ —↠⟨ ·-congᵣ (quote-quote g) ⟩ app-quote g ⌜ g ⌝

-- stepAt A = λf x. f (diag x). Keep stepAt A applied to f as syntax
-- so the object-level program can build its code from ⌜f⌝ by application.
stepAt : (A : Type ∅) → Closed ((Code ⇒ A) ⇒ Code ⇒ A)
stepAt A = ƛ ƛ (` S Z · (rename S_ (rename S_ diag) · ` Z))

stepAt-β : ∀ {A} (f : Closed (Code ⇒ A)) (q : Closed Code) → stepAt A · f · q —↠ f · (diag · q)
stepAt-β f q = _ —→⟨ ξ-·ₗ β-ƛ ⟩ _ —→⟨ β-ƛ ⟩
  _ ≡⟨ P.cong (λ h → h · (diag · q)) (cancel f q) ⟩ _ ∎

gfix : ∀ {A} → Closed (Code ⇒ A) → Closed A
gfix {A} f = g · ⌜ g ⌝ where g = stepAt A · f

gfix-spec : ∀ {A} (f : Closed (Code ⇒ A)) → gfix f —↠ f · ⌜ gfix f ⌝
gfix-spec {A} f = _ —↠⟨ stepAt-β f ⌜ g ⌝ ⟩ ·-congᵣ (diag-quote g)
  where g = stepAt A · f

-- A boxed A is represented by the code of a closed term of type A.
□_ : Type ∅ → Type ∅
□ A = Code

-- igfix A = λq. diag (app-code ⌜stepAt A⌝ q)
igfix : (A : Type ∅) → Closed (□ (□ A ⇒ A) ⇒ □ A)
igfix A = ƛ rename S_ diag · (rename S_ app-code · rename S_ ⌜ stepAt A ⌝ · ` Z)

igfix-quote : ∀ {A} (f : Closed (Code ⇒ A)) → igfix A · ⌜ f ⌝ —↠ ⌜ gfix f ⌝
igfix-quote {A} f =
  _ —→⟨ β-ƛ ⟩
  _ ≡⟨ P.cong₂ _·_ (cancel diag ⌜ f ⌝)
       (P.cong₂ (λ a s → a · s · ⌜ f ⌝) (cancel app-code ⌜ f ⌝) (cancel ⌜ stepAt A ⌝ ⌜ f ⌝)) ⟩
  _ —↠⟨ ·-congᵣ (app-quote (stepAt A) f) ⟩ diag-quote (stepAt A · f)

-- Taking f = λx. x gives a closed program that reduces to its own code.
quine : Closed Code
quine = gfix (ƛ ` Z)

quine-quotes-itself : quine —↠ ⌜ quine ⌝
quine-quotes-itself = _ —↠⟨ gfix-spec (ƛ ` Z) ⟩ _ —→⟨ β-ƛ ⟩ _ ∎
