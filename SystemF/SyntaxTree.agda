module SystemF.SyntaxTree where

open import SystemF
open import SystemF.ChurchTree using (Tree; leaf; fork; first; second)
open import Data.Nat using (ℕ; zero; suc)
open import Function using (_∘_)
import Data.Product as Product
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)

variable
  Δ Θ Ξ : TypeContext
  Γ Γ′ : Context Δ
  A B : Type Δ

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

var-tree : ℕ → Tree
var-tree n = tag 0 (number n)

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

-- Observe the annotations after a sequence of operations on free type variables.
-- This lets us use injectivity of typed syntax to cancel weakening across Λ.
data Action : TypeContext → TypeContext → Set where
  same : Action Δ Δ
  ren : TypeRename Δ Θ → Action Θ Ξ → Action Δ Ξ
  sub : TypeSubst Δ Θ → Action Θ Ξ → Action Δ Ξ

act : Action Δ Θ → Type Δ → Type Θ
act same A = A
act (ren ρ a) A = act a (typeRename ρ A)
act (sub σ a) A = act a (typeSubst σ A)

under : Action Δ Θ → Action (Δ ,·) (Θ ,·)
under same = same
under (ren ρ a) = ren (typeExt ρ) (under a)
under (sub σ a) = sub (typeExts σ) (under a)

view : Action Δ Θ → Δ ؛ Γ ⊢ A → Tree
view a (` x) = var-tree (term-index x)
view a (ƛ_ {A = T} m) = tag 1 (fork (type-tree (act a T)) (view a m))
view a (f · x) = app-tree (view a f) (view a x)
view a (Λ m) = tag 3 (view (under a) m)
view a (f ∙ T) = tag 4 (fork (view a f) (type-tree (act a T)))

Keeps : Rename Δ Γ Γ′ → Set
Keeps ρ = ∀ {T} x → term-index (ρ {T} x) ≡ term-index x

map-index : ∀ {Δ Θ Γ A} (f : Type Δ → Type Θ) (x : Δ ؛ Γ ∋ A)
  → term-index (∋-map f x) ≡ term-index x
map-index f Z = refl
map-index f (S x) = cong suc (map-index f x)

ext-index : (ρ : Rename Δ Γ Γ′) → Keeps ρ → Keeps (ext {B = B} ρ)
ext-index ρ h Z = refl
ext-index ρ h (S x) = cong suc (h x)

-- The lifted renaming may start at any offset in the target context.
ext′-index : (ρ : Rename Δ Γ Γ′) (n : ℕ → ℕ)
  → (∀ {T} x → term-index (ρ {T} x) ≡ n (term-index x))
  → ∀ {T} x → term-index (ext' ρ {T} x) ≡ n (term-index x)
ext′-index {Γ = Γ , _} ρ n h Z = trans (map-index typeWeaken (ρ Z)) (h Z)
ext′-index {Γ = Γ , _} ρ n h (S x) = ext′-index (λ y → ρ (S y)) (n ∘ suc) (λ y → h (S y)) x

view-rename : (a : Action Δ Θ) (ρ : Rename Δ Γ Γ′) → Keeps ρ
  → (m : Δ ؛ Γ ⊢ A) → view a (rename ρ m) ≡ view a m
view-rename a ρ h (` x) = cong var-tree (h x)
view-rename a ρ h (ƛ m) = cong (λ b → tag 1 (fork _ b)) (view-rename a (ext ρ) (ext-index ρ h) m)
view-rename a ρ h (f · x) = cong₂ app-tree (view-rename a ρ h f) (view-rename a ρ h x)
view-rename a ρ h (Λ m) = cong (tag 3) (view-rename (under a) (ext' ρ) (ext′-index ρ (λ n → n) h) m)
view-rename a ρ h (f ∙ T) = cong (λ b → tag 4 (fork b _)) (view-rename a ρ h f)

ctx-ren-index : ∀ {Γ : Context Δ} (ρ : TypeRename Δ Θ) → Keeps (ctxWeaken-ctxRename {Γ = Γ} ρ)
ctx-ren-index {Γ = Γ , T} ρ Z rewrite typeWeaken-typeRename ρ T = refl
ctx-ren-index {Γ = Γ , T} ρ (S x) = cong suc (ctx-ren-index ρ x)

ctx-sub-index : ∀ {Γ : Context Δ} (σ : TypeSubst Δ Θ) → Keeps (ctxWeaken-ctxSubst {Γ = Γ} σ)
ctx-sub-index {Γ = Γ , T} σ Z rewrite typeWeaken-typeSubst σ T = refl
ctx-sub-index {Γ = Γ , T} σ (S x) = cong suc (ctx-sub-index σ x)

view-ren : (a : Action Θ Ξ) (ρ : TypeRename Δ Θ) (m : Δ ؛ Γ ⊢ A)
  → view a (⊢-typeRename ρ m) ≡ view (ren ρ a) m
view-ren a ρ (` x) = cong var-tree (map-index (typeRename ρ) x)
view-ren a ρ (ƛ m) = cong (λ b → tag 1 (fork _ b)) (view-ren a ρ m)
view-ren a ρ (f · x) = cong₂ app-tree (view-ren a ρ f) (view-ren a ρ x)
view-ren a ρ (Λ m) = cong (tag 3) (trans (view-rename (under a) _ (ctx-ren-index ρ) _) (view-ren (under a) (typeExt ρ) m))
view-ren a ρ (_∙_ {A = U} f T) with typeRename ρ (U [ T ]ₜ) | typeRename-[]ₜ ρ U T
... | _ | refl = cong (λ b → tag 4 (fork b _)) (view-ren a ρ f)

view-sub : (a : Action Θ Ξ) (σ : TypeSubst Δ Θ) (m : Δ ؛ Γ ⊢ A)
  → view a (⊢-typeSubst σ m) ≡ view (sub σ a) m
view-sub a σ (` x) = cong var-tree (map-index (typeSubst σ) x)
view-sub a σ (ƛ m) = cong (λ b → tag 1 (fork _ b)) (view-sub a σ m)
view-sub a σ (f · x) = cong₂ app-tree (view-sub a σ f) (view-sub a σ x)
view-sub a σ (Λ m) = cong (tag 3) (trans (view-rename (under a) _ (ctx-sub-index σ) _) (view-sub (under a) (typeExts σ) m))
view-sub a σ (_∙_ {A = U} f T) with typeSubst σ (U [ T ]ₜ) | typeSubst-[]ₜ σ U T
... | _ | refl = cong (λ b → tag 4 (fork b _)) (view-sub a σ f)

view-same : (m : Δ ؛ Γ ⊢ A) → view same m ≡ term-tree m
view-same (` x) = refl
view-same (ƛ m) = cong (λ b → tag 1 (fork _ b)) (view-same m)
view-same (f · x) = cong₂ app-tree (view-same f) (view-same x)
view-same (Λ m) = cong (tag 3) (view-same m)
view-same (f ∙ T) = cong (λ b → tag 4 (fork b _)) (view-same f)

cancel-types : (ρ : TypeRename Δ Θ) (σ : TypeSubst Θ Δ) → (σ ∘ ρ) ≗ `_ → (T : Type Δ)
  → typeSubst σ (typeRename ρ T) ≡ T
cancel-types ρ σ h T = trans (sym (typeSubst-∘ σ ρ T)) (trans (typeSubst-cong h T) (typeSubst-` T))

lift-cancel : (ρ : TypeRename Δ Θ) (σ : TypeSubst Θ Δ) → (σ ∘ ρ) ≗ `_ → (typeExts σ ∘ typeExt ρ) ≗ `_
lift-cancel ρ σ h Z = refl
lift-cancel ρ σ h (S x) = cong typeWeaken (h x)

view-cancel : (ρ : TypeRename Δ Θ) (σ : TypeSubst Θ Δ) → (σ ∘ ρ) ≗ `_ → (m : Δ ؛ Γ ⊢ A)
  → view (ren ρ (sub σ same)) m ≡ term-tree m
view-cancel ρ σ h (` x) = refl
view-cancel ρ σ h (ƛ_ {A = T} m) rewrite cancel-types ρ σ h T = cong (λ b → tag 1 (fork _ b)) (view-cancel ρ σ h m)
view-cancel ρ σ h (f · x) = cong₂ app-tree (view-cancel ρ σ h f) (view-cancel ρ σ h x)
view-cancel ρ σ h (Λ m) = cong (tag 3) (view-cancel (typeExt ρ) (typeExts σ) (lift-cancel ρ σ h) m)
view-cancel ρ σ h (f ∙ T) rewrite cancel-types ρ σ h T = cong (λ b → tag 4 (fork b _)) (view-cancel ρ σ h f)

equal-view : {m n : Δ ؛ Γ ⊢ A} → view same m ≡ view same n → m ≡ n
equal-view {m = m} {n} h = unpack (term-tree-injective m n
  (trans (sym (view-same m)) (trans h (view-same n))))

weaken-closed-ren : (ρ : TypeRename Δ Θ) (m : Δ ؛ ∅ ⊢ A)
  → ⊢-typeRename ρ (rename (S_ {B = B}) m) ≡ rename S_ (⊢-typeRename ρ m)
weaken-closed-ren ρ m = equal-view (trans (view-ren same ρ _) (trans (view-rename (ren ρ same) S_ (λ ()) m)
  (sym (trans (view-rename same S_ (λ ()) _) (view-ren same ρ m)))))

weaken-closed-sub : (σ : TypeSubst Δ Θ) (m : Δ ؛ ∅ ⊢ A)
  → ⊢-typeSubst σ (rename (S_ {B = B}) m) ≡ rename S_ (⊢-typeSubst σ m)
weaken-closed-sub σ m = equal-view (trans (view-sub same σ _) (trans (view-rename (sub σ same) S_ (λ ()) m)
  (sym (trans (view-rename same S_ (λ ()) _) (view-sub same σ m)))))

embed-tree : (m : Δ ؛ ∅ ⊢ A) (ρ : Rename Δ ∅ Γ) → term-tree (rename ρ m) ≡ term-tree m
embed-tree m ρ = trans (sym (view-same _)) (trans (view-rename same ρ (λ ()) m) (view-same m))

type-index-ext : (ρ : TypeRename Δ Θ) → (∀ x → type-index (ρ x) ≡ type-index x)
  → ∀ x → type-index (typeExt ρ x) ≡ type-index x
type-index-ext ρ h Z = refl
type-index-ext ρ h (S x) = cong suc (h x)

type-ren-tree : (ρ : TypeRename Δ Θ) → (∀ x → type-index (ρ x) ≡ type-index x)
  → (T : Type Δ) → type-tree (typeRename ρ T) ≡ type-tree T
type-ren-tree ρ h (` x) = cong var-tree (h x)
type-ren-tree ρ h (U ⇒ V) = cong (tag 1) (cong₂ fork (type-ren-tree ρ h U) (type-ren-tree ρ h V))
type-ren-tree ρ h `⊥ = refl
type-ren-tree ρ h (`∀ U) = cong (tag 3) (type-ren-tree (typeExt ρ) (type-index-ext ρ h) U)

ren-tree : (ρ : TypeRename Δ Θ) → (∀ x → type-index (ρ x) ≡ type-index x)
  → (m : Δ ؛ Γ ⊢ A) → view (ren ρ same) m ≡ term-tree m
ren-tree ρ h (` x) = refl
ren-tree ρ h (ƛ_ {A = T} m) = cong (tag 1) (cong₂ fork (type-ren-tree ρ h T) (ren-tree ρ h m))
ren-tree ρ h (f · x) = cong₂ app-tree (ren-tree ρ h f) (ren-tree ρ h x)
ren-tree ρ h (Λ m) = cong (tag 3) (ren-tree (typeExt ρ) (type-index-ext ρ h) m)
ren-tree ρ h (f ∙ T) = cong (tag 4) (cong₂ fork (ren-tree ρ h f) (type-ren-tree ρ h T))

weaken-tree : (m : Closed A) → term-tree (⊢-typeRename S_ m) ≡ term-tree m
weaken-tree m = trans (sym (view-same _)) (trans (view-ren same S_ m) (ren-tree S_ (λ ()) m))

-- Apply a de Bruijn renaming to the variable leaves of an encoded term.
-- Type annotations have their own de Bruijn indices and are left intact.
private
  read-number : Tree → ℕ
  read-number leaf = zero
  read-number (fork _ t) = suc (read-number t)

  read-number-id : ∀ n → read-number (number n) ≡ n
  read-number-id zero = refl
  read-number-id (suc n) = cong suc (read-number-id n)

  lift-index : (ℕ → ℕ) → ℕ → ℕ
  lift-index f zero = zero
  lift-index f (suc n) = suc (f n)

  rename-tree : (ℕ → ℕ) → Tree → Tree
  rename-tree f leaf = leaf
  rename-tree f (fork label payload) with read-number label | payload
  ... | 0 | n = var-tree (f (read-number n))
  ... | 1 | fork t m = tag 1 (fork t (rename-tree (lift-index f) m))
  ... | 2 | fork m n = app-tree (rename-tree f m) (rename-tree f n)
  ... | 3 | m = tag 3 (rename-tree f m)
  ... | 4 | fork m t = tag 4 (fork (rename-tree f m) t)
  ... | _ | t = fork label t

  renamed-view : (a : Action Δ Θ) (ρ : Rename Δ Γ Γ′) (f : ℕ → ℕ) →
    (∀ {T} x → term-index (ρ {T} x) ≡ f (term-index x)) →
    (m : Δ ؛ Γ ⊢ A) → view a (rename ρ m) ≡ rename-tree f (view a m)
  renamed-view a ρ f h (` x) rewrite read-number-id (term-index x) = cong var-tree (h x)
  renamed-view a ρ f h (ƛ m) = cong (λ b → tag 1 (fork _ b))
    (renamed-view a (ext ρ) (lift-index f) (λ { Z → refl ; (S x) → cong suc (h x) }) m)
  renamed-view a ρ f h (m · n) = cong₂ app-tree (renamed-view a ρ f h m) (renamed-view a ρ f h n)
  renamed-view a ρ f h (Λ m) = cong (tag 3) (renamed-view (under a) (ext' ρ) f (ext′-index ρ f h) m)
  renamed-view a ρ f h (m ∙ T) = cong (λ b → tag 4 (fork b _)) (renamed-view a ρ f h m)

private
  instantiate-index : ∀ {Γ : Context Δ} (T : Type Δ) → Keeps (ctxSubst-Z↦ₜ-ctxWeaken {Γ = Γ} T)
  instantiate-index {Γ = Γ , A} T Z rewrite typeSubst-Z↦ₜ-typeWeaken T A = refl
  instantiate-index {Γ = Γ , A} T (S x) = cong suc (instantiate-index T x)

  view-instantiate : (T : Type Δ) {Γ : Context Δ} {U : Type (Δ ,·)} (m : Δ ,· ؛ ctxWeaken Γ ⊢ U) →
    view same (m [[ T ]]) ≡ view (sub (Z↦ₜ T) same) m
  view-instantiate T m = trans (view-rename same _ (instantiate-index T) _) (view-sub same (Z↦ₜ T) m)

rename-instantiate : (ρ : Rename Δ Γ Γ′) (f : ℕ → ℕ) (h : ∀ {T} x → term-index (ρ {T} x) ≡ f (term-index x)) →
  ∀ {U} (m : Δ ,· ؛ ctxWeaken Γ ⊢ U) (T : Type Δ) → rename (ext' ρ) m [[ T ]] ≡ rename ρ (m [[ T ]])
rename-instantiate ρ f h m T = equal-view (trans (view-instantiate T (rename (ext' ρ) m))
  (trans (renamed-view (sub (Z↦ₜ T) same) (ext' ρ) f (ext′-index ρ f h) m)
    (sym (trans (renamed-view same ρ f h _) (cong (rename-tree f) (view-instantiate T m))))))
