open import Structures using (Applicative; Products; module ReductionReasoning)

module Structures.Assemblies.CartesianClosed (Λ : Applicative) (products : Products Λ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product using (_×_; proj₁; proj₂) renaming (_,_ to _,ₚ_)
open import Data.Unit using (⊤; tt)
import Relation.Binary.PropositionalEquality as Eq
open Applicative Λ renaming (subst to s; subst-β to s-β)
module P = Products products
open import Structures.Assemblies Λ

open ReductionReasoning Λ

private variable
  A B D : Ty
  X : Assembly A
  Y : Assembly B
  Z : Assembly D

infixr 7 _×ᵃ_
_×ᵃ_ : Assembly A → Assembly B → Assembly (A P.× B)
Family.fiber (family (X ×ᵃ Y)) n = record
  { Carrier = El X n × El Y n
  ; _≈_ = λ x y → Equal X n (proj₁ x) (proj₁ y) × Equal Y n (proj₂ x) (proj₂ y)
  ; isEquivalence = record
    { refl = At.refl X n ,ₚ At.refl Y n
    ; sym = λ (e ,ₚ d) → At.sym X n e ,ₚ At.sym Y n d
    ; trans = λ (e ,ₚ d) (e′ ,ₚ d′) → At.trans X n e e′ ,ₚ At.trans Y n d d′ } }
Family.restrict (family (X ×ᵃ Y)) n (x ,ₚ y) = restrict X n x ,ₚ restrict Y n y
Family.restrict-cong (family (X ×ᵃ Y)) n (e ,ₚ d) = restrict-cong X n e ,ₚ restrict-cong Y n d
Family.Real (family (X ×ᵃ Y)) n p (x ,ₚ y) = Real X n (P.fst · p) x × Real Y n (P.snd · p) y
Family.real-cong (family (X ×ᵃ Y)) n (e ,ₚ d) (r ,ₚ t) = real-cong X n e r ,ₚ real-cong Y n d t
Family.expand (family (X ×ᵃ Y)) n h (r ,ₚ t) = expand X n (·-congᵣ h) r ,ₚ expand Y n (·-congᵣ h) t
Family.down (family (X ×ᵃ Y)) n (r ,ₚ t) = down X n r ,ₚ down Y n t
cover (X ×ᵃ Y) n (x ,ₚ y) with cover X n x | cover Y n y
... | m ,ₚ r | u ,ₚ t = P.pair m u ,ₚ (expand X n (P.fst-β m u) r ,ₚ expand Y n (P.snd-β m u) t)

π₁ : (X ×ᵃ Y) ⟶ X
map π₁ n = proj₁
respects π₁ n = proj₁
natural (π₁ {X = X}) n x = At.refl X n
tracker π₁ = P.fst
tracks π₁ n = proj₁

π₂ : (X ×ᵃ Y) ⟶ Y
map π₂ n = proj₂
respects π₂ n = proj₂
natural (π₂ {Y = Y}) n x = At.refl Y n
tracker π₂ = P.snd
tracks π₂ n = proj₂

real-pair : ∀ n {m u x y} → Real X n m x → Real Y n u y → Real (X ×ᵃ Y) n (P.pair m u) (x ,ₚ y)
real-pair {X = X} {Y = Y} n {m} {u} r t = expand X n (P.fst-β m u) r ,ₚ expand Y n (P.snd-β m u) t

-- Computational content of pairing, shared by tracking and compilation.
pair-program-β : (f : X ⟶ Y) (g : X ⟶ Z) (m : Tm _) →
  s · compose P.pack (tracker f) · tracker g · m —↠ P.pair (tracker f · m) (tracker g · m)
pair-program-β f g m =
  begin
    s · compose P.pack (tracker f) · tracker g · m
  —↠⟨ s-β (compose P.pack (tracker f)) (tracker g) m ⟩
    compose P.pack (tracker f) · m · (tracker g · m)
  —↠⟨ ·-congₗ (compose-β P.pack (tracker f) m) ⟩
    P.pack · (tracker f · m) · (tracker g · m)
  —↠⟨ P.pack-β (tracker f · m) (tracker g · m) ⟩
    P.pair (tracker f · m) (tracker g · m)
  ∎

pairing : X ⟶ Y → X ⟶ Z → X ⟶ (Y ×ᵃ Z)
map (pairing f g) n x = map f n x ,ₚ map g n x
respects (pairing f g) n e = respects f n e ,ₚ respects g n e
natural (pairing f g) n x = natural f n x ,ₚ natural g n x
tracker (pairing f g) = s · compose P.pack (tracker f) · tracker g
tracks (pairing {Y = Y} {Z = Z} f g) n {m} r =
  expand (Y ×ᵃ Z) n (pair-program-β f g m)
    (real-pair {X = Y} {Y = Z} n (tracks f n r) (tracks g n r))

pairing-cong : ∀ {A B D} {X : Assembly A} {Y : Assembly B} {Z : Assembly D}
  {f f′ : X ⟶ Y} {g g′ : X ⟶ Z} → f ≃ f′ → g ≃ g′ → pairing f g ≃ pairing f′ g′
pairing-cong e d n x = e n x ,ₚ d n x

pair-β₁ : ∀ {A B D} {X : Assembly A} {Y : Assembly B} {Z : Assembly D}
  (f : X ⟶ Y) (g : X ⟶ Z) → π₁ {X = Y} {Y = Z} ∘ pairing f g ≃ f
pair-β₁ {Y = Y} f g n x = At.refl Y n

pair-β₂ : ∀ {A B D} {X : Assembly A} {Y : Assembly B} {Z : Assembly D}
  (f : X ⟶ Y) (g : X ⟶ Z) → π₂ {X = Y} {Y = Z} ∘ pairing f g ≃ g
pair-β₂ {Z = Z} f g n x = At.refl Z n

pair-η : (f : X ⟶ (Y ×ᵃ Z)) → pairing (π₁ {X = Y} {Y = Z} ∘ f) (π₂ {X = Y} {Y = Z} ∘ f) ≃ f
pair-η {Y = Y} {Z = Z} f n x = At.refl Y n ,ₚ At.refl Z n

evaluation : ((X ⇒ᵃ Y) ×ᵃ X) ⟶ Y
map (evaluation {X = X} {Y = Y}) n (f ,ₚ x) = Implication.apply-at X Y f x
respects (evaluation {X = X} {Y = Y}) n {f ,ₚ x} {g ,ₚ y} (e ,ₚ d) = Implication.apply-respects X Y f g e d
natural (evaluation {X = X} {Y = Y}) n (f ,ₚ x) = Implication.apply-natural X Y n f x
tracker evaluation = s · P.fst · P.snd
tracks (evaluation {X = X} {Y = Y}) n {p} {f ,ₚ x} (t ,ₚ r) =
  expand Y n (s-β P.fst P.snd p) (Implication.apply-real X Y f t r)

module Curry {A B D} {X : Assembly A} {Y : Assembly B} {Z : Assembly D} (f : (X ×ᵃ Y) ⟶ Z) where
  program-β : (m : Tm A) (u : Tm B) →
    compose (s · (const · tracker f)) P.pack · m · u —↠ tracker f · P.pair m u
  program-β m u =
    begin
      compose (s · (const · tracker f)) P.pack · m · u
    —↠⟨ ·-congₗ (compose-β (s · (const · tracker f)) P.pack m) ⟩
      s · (const · tracker f) · (P.pack · m) · u
    —↠⟨ s-β (const · tracker f) (P.pack · m) u ⟩
      const · tracker f · u · (P.pack · m · u)
    —↠⟨ ·-congₗ (const-β (tracker f) u) ⟩
      tracker f · (P.pack · m · u)
    —↠⟨ ·-congᵣ (P.pack-β m u) ⟩
      tracker f · P.pair m u
    ∎

  binary : Binary X Y Z
  run binary n x y = map f n (x ,ₚ y)
  resp₂ binary n e d = respects f n (e ,ₚ d)
  natural₂ binary n x y = natural f n (x ,ₚ y)
  program₂ binary = compose (s · (const · tracker f)) P.pack
  tracks₂ binary n {m} {u} r t =
    expand Z n (program-β m u) (tracks f n (real-pair {X = X} {Y = Y} n r t))

  curry : X ⟶ (Y ⇒ᵃ Z)
  curry = Abstraction.curry binary

module Exponential {A B D} (X : Assembly A) (Y : Assembly B) (Z : Assembly D) where
  module H = Implication Y Z

  curry = Curry.curry {X = X} {Y = Y} {Z = Z}

  uncurry : X ⟶ (Y ⇒ᵃ Z) → (X ×ᵃ Y) ⟶ Z
  uncurry g = evaluation {X = Y} {Y = Z} ∘ pairing (g ∘ π₁ {X = X} {Y = Y}) (π₂ {X = X} {Y = Y})

  curry-cong : {f g : (X ×ᵃ Y) ⟶ Z} → f ≃ g → curry f ≃ curry g
  curry-cong e zero x y = e zero (x ,ₚ y)
  curry-cong {f} {g} e (suc n) x =
    curry-cong {f} {g} e n (restrict X n x) ,ₚ λ y → e (suc n) (x ,ₚ y)

  uncurry-cong : {f g : X ⟶ (Y ⇒ᵃ Z)} → f ≃ g → uncurry f ≃ uncurry g
  uncurry-cong {f} {g} e n (x ,ₚ y) =
    H.apply-respects (map f n x) (map g n x) (e n x) (At.refl Y n)

  curry-β : (f : (X ×ᵃ Y) ⟶ Z) → uncurry (curry f) ≃ f
  curry-β f zero (x ,ₚ y) = At.refl Z zero
  curry-β f (suc n) (x ,ₚ y) = At.refl Z (suc n)

  agree-zero : (f g : H.Element zero) → (∀ y → Equal Z zero (H.apply-at f y) (H.apply-at g y))
    → Equal (Y ⇒ᵃ Z) zero f g
  agree-zero (H.element (first a) _ _ _) (H.element (first b) _ _ _) e = e

  agree-suc : ∀ n (f g : H.Element (suc n))
    → Equal (Y ⇒ᵃ Z) n (restrict (Y ⇒ᵃ Z) n f) (restrict (Y ⇒ᵃ Z) n g)
    → (∀ y → Equal Z (suc n) (H.apply-at f y) (H.apply-at g y))
    → Equal (Y ⇒ᵃ Z) (suc n) f g
  agree-suc n (H.element (extend h a) _ _ _) (H.element (extend j b) _ _ _) e d = e ,ₚ d

  curry-η : (g : X ⟶ (Y ⇒ᵃ Z)) → curry (uncurry g) ≃ g
  curry-η g zero x = agree-zero (map (curry (uncurry g)) zero x) (map g zero x) (λ y → At.refl Z zero)
  curry-η g (suc n) x = agree-suc n f′ g′ lower (λ y → At.refl Z (suc n))
    where
      f′ = map (curry (uncurry g)) (suc n) x
      g′ = map g (suc n) x
      j = H.actions (map g n (restrict X n x))
      k = H.actions (restrict (Y ⇒ᵃ Z) n g′)
      lower = H.transitive (H.actions (restrict (Y ⇒ᵃ Z) n f′)) j k
        (curry-η g n (restrict X n x)) (H.symmetric k j (natural g n x))

-- Instantiate strong Löb at A ∧ □A (Visser, Theorem 8.2).
-- https://www.phil.uu.nl/ozsl/articles/visser02.pdf
-- In context a : A, the step takes z : □(A ∧ □A) to (a , □π₁ z).
module StrongLöb {Box : Ty → Ty}
  (□_ : ∀ {A} → Assembly A → Assembly (Box A))
  (map□ : ∀ {A B} {X : Assembly A} {Y : Assembly B} → X ⟶ Y → □ X ⟶ □ Y) where

  strong-löb→strength : (X : Assembly A) →
    ((□ (X ×ᵃ □ X) ⇒ᵃ (X ×ᵃ □ X)) ⟶ (X ×ᵃ □ X)) → X ⟶ □ X
  strong-löb→strength X strong =
    π₂ {X = X} {Y = □ X} ∘ strong ∘ Exponential.curry X (□ P) P step
    where
      P = X ×ᵃ □ X
      project : □ P ⟶ □ X
      project = map□ (π₁ {X = X} {Y = □ X})
      step : (X ×ᵃ □ P) ⟶ P
      step = pairing (π₁ {X = X} {Y = □ P}) (project ∘ π₂ {X = X} {Y = □ P})
