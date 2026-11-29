open import Structures using (Applicative)

module Structures.Assemblies (Λ : Applicative) where

-- Typed, stage-indexed assemblies in the style of Chen and Ko,
-- “Realising Intensional S4 and GL Modalities”, §§3–5. Coverage gives a
-- witness for each fiber element; hom equality compares the underlying maps.

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to _,ₚ_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as Eq
open Applicative Λ
private variable A B D E : Ty

-- Restriction forgets one stage of information. A single closed
-- term continues to realise the restricted value.
record Family (A : Ty) : Set₁ where
  field
    fiber : ℕ → Setoid 0ℓ 0ℓ

  El : ℕ → Set
  El n = Setoid.Carrier (fiber n)

  Equal : (n : ℕ) → El n → El n → Set
  Equal n = Setoid._≈_ (fiber n)

  field
    restrict : ∀ n → El (suc n) → El n
    restrict-cong : ∀ n {x y} → Equal (suc n) x y → Equal n (restrict n x) (restrict n y)
    Real : ∀ n → Tm A → El n → Set
    real-cong : ∀ n {m x y} → Equal n x y → Real n m x → Real n m y
    expand : ∀ n {m u x} → m —↠ u → Real n u x → Real n m x
    down : ∀ n {m x} → Real (suc n) m x → Real n m (restrict n x)

record Assembly (A : Ty) : Set₁ where
  field family : Family A
  open Family family public
  field cover : ∀ n x → Σ (Tm A) λ m → Real n m x

open Assembly public
module At {A} (X : Assembly A) (n : ℕ) = Setoid (fiber X n)

infixr 2 _⟶_
record _⟶_ (X : Assembly A) (Y : Assembly B) : Set where
  field
    map : ∀ n → El X n → El Y n
    respects : ∀ n {x y} → Equal X n x y → Equal Y n (map n x) (map n y)
    natural : ∀ n x → Equal Y n (restrict Y n (map (suc n) x)) (map n (restrict X n x))
    tracker : Tm (_ ⇒ _)
    tracks : ∀ n {m x} → Real X n m x → Real Y n (tracker · m) (map n x)

open _⟶_ public

private variable
  X : Assembly A
  Y : Assembly B
  Z : Assembly D
  W : Assembly E

identity : X ⟶ X
map identity n x = x
respects identity n e = e
natural (identity {X = X}) n x = At.refl X n
tracker identity = id
tracks (identity {X = X}) n {m} = expand X n (id-β m)

infixr 8 _∘_
_∘_ : Y ⟶ Z → X ⟶ Y → X ⟶ Z
map (g ∘ f) n x = map g n (map f n x)
respects (g ∘ f) n e = respects g n (respects f n e)
natural (_∘_ {Z = Z} g f) n x = At.trans Z n (natural g n (map f (suc n) x)) (respects g n (natural f n x))
tracker (g ∘ f) = compose (tracker g) (tracker f)
tracks (_∘_ {Z = Z} g f) n {m} r =
  expand Z n (compose-β (tracker g) (tracker f) m) (tracks g n (tracks f n r))

-- Morphisms are equal when their actions on all stage values agree.
infix 4 _≃_
_≃_ : (f g : X ⟶ Y) → Set
_≃_ {X = X} {Y = Y} f g = ∀ n x → Equal Y n (map f n x) (map g n x)

hom : (X : Assembly A) (Y : Assembly B) → Setoid 0ℓ 0ℓ
hom X Y = record
  { Carrier = X ⟶ Y
  ; _≈_ = _≃_
  ; isEquivalence = record
    { refl = λ n x → At.refl Y n
    ; sym = λ e n x → At.sym Y n (e n x)
    ; trans = λ e d n x → At.trans Y n (e n x) (d n x) } }

identityˡ : (f : X ⟶ Y) → identity ∘ f ≃ f
identityˡ {Y = Y} f n x = At.refl Y n

identityʳ : (f : X ⟶ Y) → f ∘ identity ≃ f
identityʳ {Y = Y} f n x = At.refl Y n

assoc : (h : Z ⟶ W) (g : Y ⟶ Z) (f : X ⟶ Y) → (h ∘ g) ∘ f ≃ h ∘ (g ∘ f)
assoc {W = W} h g f n x = At.refl W n

∘-cong : {f f′ : X ⟶ Y} {g g′ : Y ⟶ Z} → g ≃ g′ → f ≃ f′ → g ∘ f ≃ g′ ∘ f′
∘-cong {Z = Z} {f = f} {g′ = g′} e d n x = At.trans Z n (e n (map f n x)) (respects g′ n (d n x))

-- Delay is applied before naming. Its stage-zero unit can have no realiser
-- if A has no closed terms. Naming below supplies coverage at the boxed type.
Later : Assembly A → Family A
Family.fiber (Later X) zero = Eq.setoid ⊤
Family.fiber (Later X) (suc n) = fiber X n
Family.restrict (Later X) zero x = tt
Family.restrict (Later X) (suc n) = restrict X n
Family.restrict-cong (Later X) zero e = Eq.refl
Family.restrict-cong (Later X) (suc n) = restrict-cong X n
Family.Real (Later X) zero m x = ⊤
Family.Real (Later X) (suc n) = Real X n
Family.real-cong (Later X) zero e r = tt
Family.real-cong (Later X) (suc n) = real-cong X n
Family.expand (Later X) zero h r = tt
Family.expand (Later X) (suc n) = expand X n
Family.down (Later X) zero r = tt
Family.down (Later X) (suc n) = down X n

-- A name exposes the syntax of a particular realiser alongside its value.
-- Equality remembers that syntax and uses the original equality of values.
record Name (P : Family A) (n : ℕ) : Set where
  constructor name
  field
    term : Tm _
    value : Family.El P n
    witness : Family.Real P n term value
open Name public

Named : (quote′ : Tm A → Tm B) → Family A → Assembly B
Family.fiber (family (Named quote′ P)) n = record
  { Carrier = Name P n
  ; _≈_ = λ x y → (term x Eq.≡ term y) × (Family.Equal P n (value x) (value y))
  ; isEquivalence = record
    { refl = Eq.refl ,ₚ S.refl
    ; sym = λ (e ,ₚ d) → Eq.sym e ,ₚ S.sym d
    ; trans = λ (e ,ₚ d) (e′ ,ₚ d′) → Eq.trans e e′ ,ₚ S.trans d d′ } }
  where module S = Setoid (Family.fiber P n)
Family.restrict (family (Named quote′ P)) n (name m x r) = name m (Family.restrict P n x) (Family.down P n r)
Family.restrict-cong (family (Named quote′ P)) n (e ,ₚ d) = e ,ₚ Family.restrict-cong P n d
Family.Real (family (Named quote′ P)) n q x = q —↠ quote′ (term x)
Family.real-cong (family (Named quote′ P)) n (Eq.refl ,ₚ _) h = h
Family.expand (family (Named quote′ P)) n = trans
Family.down (family (Named quote′ P)) n h = h
cover (Named quote′ P) n x = quote′ (term x) ,ₚ done

-- The carrier of an implication at stage n must specify a function at
-- every stage up to n, commuting with restriction between adjacent stages.
-- Lists of these functions make restriction just removal of the last one.
record Action (X : Assembly A) (Y : Assembly B) (n : ℕ) : Set where
  constructor action
  field
    apply : El X n → El Y n
    congruent : ∀ {x y} → Equal X n x y → Equal Y n (apply x) (apply y)
open Action public

data History (T : ℕ → Set) : ℕ → Set where
  first : T zero → History T zero
  extend : ∀ {n} → History T n → T (suc n) → History T (suc n)

latest : ∀ {T n} → History T n → T n
latest (first a) = a
latest (extend h a) = a

module Implication {A B} (X : Assembly A) (Y : Assembly B) where
  Actions = History (Action X Y)

  Coherent : ∀ {n} → Actions n → Set
  Coherent (first a) = ⊤
  Coherent (extend {n} h a) = Coherent h ×
    (∀ x → Equal Y n (restrict Y n (apply a x)) (apply (latest h) (restrict X n x)))

  Tracks : ∀ {n} → Tm (A ⇒ B) → Actions n → Set
  Tracks f (first a) = ∀ {m x} → Real X zero m x → Real Y zero (f · m) (apply a x)
  Tracks f (extend {n} h a) = Tracks f h ×
    (∀ {m x} → Real X (suc n) m x → Real Y (suc n) (f · m) (apply a x))

  record Element (n : ℕ) : Set where
    constructor element
    field
      actions : Actions n
      coherent : Coherent actions
      program : Tm (A ⇒ B)
      tracking : Tracks program actions
  open Element public

  -- Each component is compared pointwise, independently of its tracker.
  Agree : ∀ {n} → Actions n → Actions n → Set
  Agree (first a) (first b) = ∀ x → Equal Y zero (apply a x) (apply b x)
  Agree (extend {n} h a) (extend j b) = Agree h j ×
    (∀ x → Equal Y (suc n) (apply a x) (apply b x))

  same : ∀ {n} (h : Actions n) → Agree h h
  same (first a) = λ x → At.refl Y zero
  same (extend {n} h a) = same h ,ₚ λ x → At.refl Y (suc n)

  symmetric : ∀ {n} (h j : Actions n) → Agree h j → Agree j h
  symmetric (first a) (first b) e x = At.sym Y zero (e x)
  symmetric (extend {n} h a) (extend j b) (e ,ₚ d) = symmetric h j e ,ₚ λ x → At.sym Y (suc n) (d x)

  transitive : ∀ {n} (h j k : Actions n) → Agree h j → Agree j k → Agree h k
  transitive (first a) (first b) (first c) e d x = At.trans Y zero (e x) (d x)
  transitive (extend {n} h a) (extend j b) (extend k c) (e ,ₚ u) (d ,ₚ v) =
    transitive h j k e d ,ₚ λ x → At.trans Y (suc n) (u x) (v x)

  change : ∀ {n f} (h j : Actions n) → Agree h j → Tracks f h → Tracks f j
  change (first a) (first b) e r {x = x} s = real-cong Y zero (e x) (r s)
  change (extend {n} h a) (extend j b) (e ,ₚ d) (r ,ₚ t) =
    change h j e r ,ₚ λ { {x = x} s → real-cong Y (suc n) (d x) (t s) }

  expand-tracker : ∀ {n f g} (h : Actions n) → f —↠ g → Tracks g h → Tracks f h
  expand-tracker (first a) e r s = expand Y zero (·-congₗ e) (r s)
  expand-tracker (extend {n} h a) e (r ,ₚ t) = expand-tracker h e r ,ₚ λ s → expand Y (suc n) (·-congₗ e) (t s)

  apply-at : ∀ {n} → Element n → El X n → El Y n
  apply-at f = apply (latest (actions f))

  apply-respects : ∀ {n} (f g : Element n) → Agree (actions f) (actions g) → ∀ {x y}
    → Equal X n x y → Equal Y n (apply-at f x) (apply-at g y)
  apply-respects (element (first a) _ _ _) (element (first b) _ _ _) e d =
    At.trans Y zero (e _) (congruent b d)
  apply-respects (element (extend {n} h a) _ _ _) (element (extend j b) _ _ _) (_ ,ₚ e) d =
    At.trans Y (suc n) (e _) (congruent b d)

  apply-real : ∀ {n f m x} (a : Element n) → Tracks f (actions a) → Real X n m x
    → Real Y n (f · m) (apply-at a x)
  apply-real (element (first a) _ _ _) t = t
  apply-real (element (extend h a) _ _ _) = λ t → proj₂ t

  arrow : Assembly (A ⇒ B)
  Family.fiber (family arrow) n = record
    { Carrier = Element n
    ; _≈_ = λ f g → Agree (actions f) (actions g)
    ; isEquivalence = record
      { refl = λ {x} → same (actions x)
      ; sym = λ {x y} → symmetric (actions x) (actions y)
      ; trans = λ {x y z} → transitive (actions x) (actions y) (actions z) } }
  Family.restrict (family arrow) n (element (extend h a) (c ,ₚ _) p (r ,ₚ _)) = element h c p r
  Family.restrict-cong (family arrow) n {element (extend h a) _ _ _} {element (extend j b) _ _ _} = proj₁
  Family.Real (family arrow) n f x = Tracks f (actions x)
  Family.real-cong (family arrow) n {x = x} {y} = change (actions x) (actions y)
  Family.expand (family arrow) n {x = x} = expand-tracker (actions x)
  Family.down (family arrow) n {x = element (extend h a) _ _ _} = proj₁
  cover arrow n x = program x ,ₚ tracking x

  apply-natural : ∀ n (f : Element (suc n)) x →
    Equal Y n (restrict Y n (apply-at f x)) (apply-at (restrict arrow n f) (restrict X n x))
  apply-natural n (element (extend h a) (_ ,ₚ c) _ _) = c

infixr 6 _⇒ᵃ_
_⇒ᵃ_ : Assembly A → Assembly B → Assembly (A ⇒ B)
_⇒ᵃ_ = Implication.arrow

-- A curried program tracking a binary operation gives a morphism into ⇒ᵃ.
record Binary (X : Assembly A) (Y : Assembly B) (Z : Assembly D) : Set where
  field
    run : ∀ n → El X n → El Y n → El Z n
    resp₂ : ∀ n {x x′ y y′} → Equal X n x x′ → Equal Y n y y′ → Equal Z n (run n x y) (run n x′ y′)
    natural₂ : ∀ n x y → Equal Z n (restrict Z n (run (suc n) x y)) (run n (restrict X n x) (restrict Y n y))
    program₂ : Tm (_ ⇒ _ ⇒ _)
    tracks₂ : ∀ n {m u x y} → Real X n m x → Real Y n u y → Real Z n (program₂ · m · u) (run n x y)
open Binary public

module Abstraction {A B D} {X : Assembly A} {Y : Assembly B} {Z : Assembly D} (b : Binary X Y Z) where
  module H = Implication Y Z

  at : ∀ n → El X n → Action Y Z n
  at n x = action (run b n x) (resp₂ b n (At.refl X n))

  history : ∀ n → El X n → H.Actions n
  history zero x = first (at zero x)
  history (suc n) x = extend (history n (restrict X n x)) (at (suc n) x)

  latest-at : ∀ n x → latest (history n x) Eq.≡ at n x
  latest-at zero x = Eq.refl
  latest-at (suc n) x = Eq.refl

  consistent : ∀ n x → H.Coherent (history n x)
  consistent zero x = tt
  consistent (suc n) x rewrite latest-at n (restrict X n x) =
    consistent n (restrict X n x) ,ₚ natural₂ b n x

  ext : ∀ n {x y} → Equal X n x y → H.Agree (history n x) (history n y)
  ext zero e y = resp₂ b zero e (At.refl Y zero)
  ext (suc n) e = ext n (restrict-cong X n e) ,ₚ λ y → resp₂ b (suc n) e (At.refl Y (suc n))

  tracked : ∀ n {m x} → Real X n m x → H.Tracks (program₂ b · m) (history n x)
  tracked zero r = tracks₂ b zero r
  tracked (suc n) r = tracked n (down X n r) ,ₚ tracks₂ b (suc n) r

  curry : X ⟶ (Y ⇒ᵃ Z)
  map curry n x = H.element (history n x) (consistent n x) (program₂ b · proj₁ (cover X n x)) (tracked n (proj₂ (cover X n x)))
  respects curry n = ext n
  natural curry n x = H.same (history n (restrict X n x))
  tracker curry = program₂ b
  tracks curry n = tracked n

-- Any inhabited realiser type supports a terminal assembly.
module Terminal {A} (u : Tm A) where
  one : Assembly A
  Family.fiber (family one) n = Eq.setoid ⊤
  Family.restrict (family one) n x = tt
  Family.restrict-cong (family one) n e = Eq.refl
  Family.Real (family one) n m x = ⊤
  Family.real-cong (family one) n e r = tt
  Family.expand (family one) n h r = tt
  Family.down (family one) n r = tt
  cover one n x = u ,ₚ tt

  terminate : X ⟶ one
  map terminate n x = tt
  respects terminate n e = Eq.refl
  natural terminate n x = Eq.refl
  tracker terminate = const · u
  tracks terminate n r = tt

  unique : (f : X ⟶ one) → f ≃ terminate
  unique f n x = Eq.refl
