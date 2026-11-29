module CombinedQuotation.Assemblies where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; proj₁; proj₂) renaming (_,_ to _,ₚ_)
open import Data.Unit using (tt)
import Relation.Binary.PropositionalEquality as Eq
open import SystemF using (Type; ∅; Closed; _⇒_; _·_; _—↠_; done; —↠-trans; ·-congₗ; ·-congᵣ)
open import SystemF.Assemblies public
open import SystemF.Assemblies.CartesianClosed public
open import SystemF.Applicative using (systemF)
open import Structures using (Applicative)
import SelfInterpreter as E
import ChurchEncoding as C
import CombinedQuotation as Q
import CombinedQuotation.Interactions as I
import CombinedQuotation.Realizability as R

private variable
  A B : Type ∅
  X : Assembly A
  Y : Assembly B

⊠_ : Assembly A → Assembly (Q.⊠ A)
⊠ X = Named Q.`quote (family X)

□_ : Assembly A → Assembly (C.□ A)
□ X = Named C.⌜_⌝ (Later X)

-- Forgetting which value is realised recovers precisely the staged predicates.
Valid : (X : Assembly A) → R.Stages.Family A
Valid X n m = Σ (El X n) (Real X n m)

explicit-out : ∀ n {q} → Valid (⊠ X) n q → R.Stages.⊠ˢ (Valid X) n q
explicit-out n (name m x r ,ₚ h) = m ,ₚ h ,ₚ (x ,ₚ r)

explicit-in : ∀ n {q} → R.Stages.⊠ˢ (Valid X) n q → Valid (⊠ X) n q
explicit-in n (m ,ₚ h ,ₚ (x ,ₚ r)) = name m x r ,ₚ h

implicit-out : ∀ n {q} → Valid (□ X) n q → R.Stages.□ˢ (Valid X) n q
implicit-out zero (name m _ _ ,ₚ h) = m ,ₚ h ,ₚ tt
implicit-out (suc n) (name m x r ,ₚ h) = m ,ₚ h ,ₚ (x ,ₚ r)

implicit-in : ∀ n {q} → R.Stages.□ˢ (Valid X) n q → Valid (□ X) n q
implicit-in zero (m ,ₚ h ,ₚ _) = name m tt tt ,ₚ h
implicit-in (suc n) (m ,ₚ h ,ₚ (x ,ₚ r)) = name m x r ,ₚ h

unquoteᵃ : ⊠ X ⟶ X
map unquoteᵃ n = value
respects unquoteᵃ n = proj₂
natural (unquoteᵃ {X = X}) n x = At.refl X n
tracker unquoteᵃ = Q.`unquote
tracks (unquoteᵃ {X = X}) n {p} {name m x r} h = expand X n (I.unquote-payload p m h) r

duplicate : ⊠ X ⟶ ⊠ (⊠ X)
map duplicate n x = name (Q.`quote (term x)) x (done _)
respects duplicate n e = Eq.cong Q.`quote (proj₁ e) ,ₚ e
natural (duplicate {X = X}) n x = Eq.refl ,ₚ Eq.refl ,ₚ At.refl X n
tracker duplicate = Q.`4
tracks duplicate n {x = x} h = —↠-trans (·-congᵣ h) (Q.four-quote (term x))

forget : ⊠ X ⟶ □ X
map forget zero x = name (term x) tt tt
map (forget {X = X}) (suc n) (name m x r) = name m (restrict X n x) (down X n r)
respects forget zero (e ,ₚ _) = e ,ₚ Eq.refl
respects (forget {X = X}) (suc n) (e ,ₚ d) = e ,ₚ restrict-cong X n d
natural forget zero x = Eq.refl ,ₚ Eq.refl
natural (forget {X = X}) (suc n) x = Eq.refl ,ₚ At.refl X n
tracker forget = Q.forget
tracks forget zero {x = x} h = —↠-trans (·-congᵣ h) (Q.forget-quote (term x))
tracks forget (suc n) {x = x} h = —↠-trans (·-congᵣ h) (Q.forget-quote (term x))

-- Necessitation quotes the realiser of a global element. Applying its
-- tracker to the same closed unit realiser works uniformly at every stage.
module Unit = Terminal E.`id

necessitate-⊠ : Unit.one ⟶ X → Unit.one ⟶ ⊠ X
map (necessitate-⊠ f) n _ = name (tracker f · E.`id) (map f n tt) (tracks f n {m = E.`id} {x = tt} tt)
respects (necessitate-⊠ {X = X} f) n e = Eq.refl ,ₚ At.refl X n
natural (necessitate-⊠ f) n _ = Eq.refl ,ₚ natural f n tt
tracker (necessitate-⊠ f) = Applicative.const systemF · Q.`quote (tracker f · E.`id)
tracks (necessitate-⊠ f) n {m} _ = Applicative.const-β systemF (Q.`quote (tracker f · E.`id)) m

necessitate-□ : Unit.one ⟶ X → Unit.one ⟶ □ X
necessitate-□ f = forget ∘ necessitate-⊠ f

box-code : □ X ⟶ ⊠ (□ X)
map box-code n x = name C.⌜ term x ⌝ x (done _)
respects box-code n e = Eq.cong C.⌜_⌝ (proj₁ e) ,ₚ e
natural (box-code {X = X}) n x = Eq.refl ,ₚ At.refl (□ X) n {x = restrict (□ X) n x}
tracker (box-code {A}) = I.box-code A
tracks (box-code {A}) n {x = x} h = —↠-trans (·-congᵣ h) (I.box-code-β A (C.term-tree (term x)))

code-box : □ X ⟶ □ (⊠ X)
map code-box zero x = name (Q.`quote (term x)) tt tt
map code-box (suc n) (name m x r) = name (Q.`quote m) (name m x r) (done _)
respects code-box zero (e ,ₚ _) = Eq.cong Q.`quote e ,ₚ Eq.refl
respects code-box (suc n) e = Eq.cong Q.`quote (proj₁ e) ,ₚ e
natural code-box zero x = Eq.refl ,ₚ Eq.refl
natural (code-box {X = X}) (suc n) x = Eq.refl ,ₚ Eq.refl ,ₚ At.refl X n
tracker (code-box {A}) = I.code-box A
tracks code-box zero {x = x} h = —↠-trans (·-congᵣ h) (I.code-box-β (term x))
tracks code-box (suc n) {x = x} h = —↠-trans (·-congᵣ h) (I.code-box-β (term x))

-- Lifting a particular tracked map quotes an application of its tracker.
-- Two extensionally equal maps may choose different programs.
explicit-map : X ⟶ Y → ⊠ X ⟶ ⊠ Y
map (explicit-map f) n (name m x r) = name (tracker f · m) (map f n x) (tracks f n r)
respects (explicit-map f) n (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ respects f n d
natural (explicit-map f) n x = Eq.refl ,ₚ natural f n (value x)
tracker (explicit-map f) = Q.`K · Q.`quote (tracker f)
tracks (explicit-map f) n {x = x} h = —↠-trans (·-congᵣ h) (Q.K-quote (tracker f) (term x))

implicit-map : X ⟶ Y → □ X ⟶ □ Y
map (implicit-map f) zero x = name (tracker f · term x) tt tt
map (implicit-map f) (suc n) (name m x r) = name (tracker f · m) (map f n x) (tracks f n r)
respects (implicit-map f) zero (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ Eq.refl
respects (implicit-map f) (suc n) (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ respects f n d
natural (implicit-map f) zero x = Eq.refl ,ₚ Eq.refl
natural (implicit-map f) (suc n) x = Eq.refl ,ₚ natural f n (value x)
tracker (implicit-map f) = C.app-code · C.⌜ tracker f ⌝
tracks (implicit-map f) zero {x = x} h = —↠-trans (·-congᵣ h) (C.app-quote (tracker f) (term x))
tracks (implicit-map f) (suc n) {x = x} h = —↠-trans (·-congᵣ h) (C.app-quote (tracker f) (term x))

swap-⊠□ : ⊠ (□ X) ⟶ □ (⊠ X)
swap-⊠□ = code-box ∘ unquoteᵃ

defer-unquote : □ (⊠ X) ⟶ ⊠ (□ X)
defer-unquote = box-code ∘ implicit-map unquoteᵃ

-- The programs obtained by assembly composition are the existing trackers.
swap-tracker : ∀ {A} {X : Assembly A} → tracker (swap-⊠□ {X = X}) Eq.≡ I.swap-⊠□ A
swap-tracker = Eq.refl

defer-tracker : ∀ {A} {X : Assembly A} → tracker (defer-unquote {X = X}) Eq.≡ I.defer-unquote A
defer-tracker = Eq.refl

-- K applies the function denoted by a boxed tracker to the argument value.
-- The new name is the raw application f · m at both box types.
module Distribution {A B} (X : Assembly A) (Y : Assembly B) where
  module H = Implication X Y

  explicit-application : Binary (⊠ (X ⇒ᵃ Y)) (⊠ X) (⊠ Y)
  run explicit-application n (name f a t) (name m x r) =
    name (f · m) (H.apply-at a x) (H.apply-real a t r)
  resp₂ explicit-application n {x = a} {x′ = b} (e ,ₚ d) (e′ ,ₚ d′) =
    Eq.cong₂ _·_ e e′ ,ₚ H.apply-respects (value a) (value b) d d′
  natural₂ explicit-application n a x = Eq.refl ,ₚ H.apply-natural n (value a) (value x)
  program₂ explicit-application = Q.`K
  tracks₂ explicit-application n {x = a} {y} h j =
    —↠-trans (·-congₗ (·-congᵣ h)) (—↠-trans (·-congᵣ j) (Q.K-quote (term a) (term y)))

  explicit-K : ⊠ (X ⇒ᵃ Y) ⟶ (⊠ X ⇒ᵃ ⊠ Y)
  explicit-K = Abstraction.curry explicit-application

  implicit-application : Binary (□ (X ⇒ᵃ Y)) (□ X) (□ Y)
  run implicit-application zero a x = name (term a · term x) tt tt
  run implicit-application (suc n) (name f a t) (name m x r) =
    name (f · m) (H.apply-at a x) (H.apply-real a t r)
  resp₂ implicit-application zero (e ,ₚ _) (e′ ,ₚ _) = Eq.cong₂ _·_ e e′ ,ₚ Eq.refl
  resp₂ implicit-application (suc n) {x = a} {x′ = b} (e ,ₚ d) (e′ ,ₚ d′) =
    Eq.cong₂ _·_ e e′ ,ₚ H.apply-respects (value a) (value b) d d′
  natural₂ implicit-application zero a x = Eq.refl ,ₚ Eq.refl
  natural₂ implicit-application (suc n) a x = Eq.refl ,ₚ H.apply-natural n (value a) (value x)
  program₂ implicit-application = C.app-code
  tracks₂ implicit-application zero {x = a} {y} h j =
    —↠-trans (·-congₗ (·-congᵣ h)) (—↠-trans (·-congᵣ j) (C.app-quote (term a) (term y)))
  tracks₂ implicit-application (suc n) {x = a} {y} h j =
    —↠-trans (·-congₗ (·-congᵣ h)) (—↠-trans (·-congᵣ j) (C.app-quote (term a) (term y)))

  implicit-K : □ (X ⇒ᵃ Y) ⟶ (□ X ⇒ᵃ □ Y)
  implicit-K = Abstraction.curry implicit-application

-- The GL axiom is a morphism on the implication assembly. At a successor,
-- the quoted tracker comes with its action on every smaller stage.
module Löb {A} (X : Assembly A) where
  module H = Implication (□ X) X

  Result : ∀ n → Closed (C.□ A ⇒ A) → Set
  Result n f = Σ (El X n) (Real X n (C.gfix f))

  solve : ∀ {n} (f : Closed (C.□ A ⇒ A)) (h : H.Actions n) → H.Tracks f h → Result n f
  solve f (first a) t = apply a x ,ₚ expand X zero (C.gfix-spec f) (t {x = x} (done _))
    where x = name (C.gfix f) tt tt
  solve f (extend {n} h a) (t ,ₚ u) =
    apply a x ,ₚ expand X (suc n) (C.gfix-spec f) (u {x = x} (done _))
    where
      previous-result = solve f h t
      x = name (C.gfix f) (proj₁ previous-result) (proj₂ previous-result)

  solve-cong : ∀ {n f} (h j : H.Actions n) (t : H.Tracks f h) (u : H.Tracks f j) → H.Agree h j
    → Equal X n (proj₁ (solve f h t)) (proj₁ (solve f j u))
  solve-cong (first a) (first b) t u e = e _
  solve-cong (extend {n} h a) (extend j b) (t ,ₚ _) (u ,ₚ _) (e ,ₚ d) =
    At.trans X (suc n) (congruent a (Eq.refl ,ₚ solve-cong h j t u e)) (d _)

  solve-down : ∀ {n f} (h : H.Actions n) (a : Action (□ X) X (suc n))
    → (c : H.Coherent (extend h a)) (t : H.Tracks f (extend h a))
    → Equal X n (restrict X n (proj₁ (solve f (extend h a) t))) (proj₁ (solve f h (proj₁ t)))
  solve-down (first b) a (_ ,ₚ d) t = d _
  solve-down (extend {n} h b) a (c ,ₚ d) (t ,ₚ u) =
    At.trans X (suc n) (d _) (congruent b (Eq.refl ,ₚ solve-down h b c t))

  löb : □ (□ X ⇒ᵃ X) ⟶ □ X
  map löb zero (name f _ _) = name (C.gfix f) tt tt
  map löb (suc n) (name f a t) = name (C.gfix f) (proj₁ result) (proj₂ result)
    where result = solve f (H.actions a) t
  respects löb zero (e ,ₚ _) = Eq.cong C.gfix e ,ₚ Eq.refl
  respects löb (suc n) {name f a t} {name .f b u} (Eq.refl ,ₚ d) =
    Eq.refl ,ₚ solve-cong (H.actions a) (H.actions b) t u d
  natural löb zero x = Eq.refl ,ₚ Eq.refl
  natural löb (suc n) (name f (H.element (extend h a) c p r) t) = Eq.refl ,ₚ solve-down h a c t
  tracker löb = C.igfix A
  tracks löb zero {x = x} h = —↠-trans (·-congᵣ h) (C.igfix-quote (term x))
  tracks löb (suc n) {x = x} h = —↠-trans (·-congᵣ h) (C.igfix-quote (term x))

-- The mixed reflection axiom of EI already fails on carriers at stage zero.
module MixedReflection where
  empty : Assembly C.Code
  Family.fiber (family empty) n = Eq.setoid ⊥
  Family.restrict (family empty) n ()
  Family.restrict-cong (family empty) n {()}
  Family.Real (family empty) n m ()
  Family.real-cong (family empty) n {x = ()}
  Family.expand (family empty) n {x = ()}
  Family.down (family empty) n {x = ()}
  cover empty n ()

  sample : El (⊠ (□ empty)) zero
  sample = name C.⌜ m ⌝ (name m tt tt) (done _)
    where m = C.encode C.leaf

  no-mixed-reflection : (⊠ (□ empty) ⟶ empty) → ⊥
  no-mixed-reflection f = map f zero sample

  -- Tracker application puts a redex in the name even for the identity.
  -- Thus implicit-map alone does not satisfy the identity law of a functor.
  no-map-identity : implicit-map (identity {X = empty}) ≃ identity → ⊥
  no-map-identity e with proj₁ (e zero (value sample))
  ... | ()

  -- Even on this canonical name, the round trip quotes an unquote redex.
  no-round-trip : defer-unquote ∘ swap-⊠□ ≃ identity {X = ⊠ (□ empty)} → ⊥
  no-round-trip e with C.quote-injective (Q.`unquote · Q.`quote (C.encode C.leaf)) (C.encode C.leaf) (proj₁ (e zero sample))
  ... | ()
