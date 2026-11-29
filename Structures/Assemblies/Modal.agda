open import Structures using (Applicative; Quotation; ExplicitQuotation; IntensionalFixedPoints;
                              QuotationConversions; module InteractionPrograms; Products)

module Structures.Assemblies.Modal (Λ : Applicative) where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product using (Σ; proj₁; proj₂) renaming (_,_ to _,ₚ_)
open import Data.Unit using (tt)
import Relation.Binary.PropositionalEquality as Eq
open Applicative Λ
open import Structures.Assemblies Λ

private variable
  A B : Ty
  X : Assembly A
  Y : Assembly B

module Current (quotation : Quotation Λ) where
  private module E = Quotation quotation

  ⊠_ : Assembly A → Assembly (E.Box A)
  ⊠ X = Named E.⌜_⌝ (family X)

  -- Lifting a particular tracked map quotes an application of its tracker.
  -- Two extensionally equal maps may choose different programs.
  explicit-map : X ⟶ Y → ⊠ X ⟶ ⊠ Y
  map (explicit-map f) n (name m x r) = name (tracker f · m) (map f n x) (tracks f n r)
  respects (explicit-map f) n (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ respects f n d
  natural (explicit-map f) n x = Eq.refl ,ₚ natural f n (value x)
  tracker (explicit-map f) = E.app-code · E.⌜ tracker f ⌝
  tracks (explicit-map f) n {x = x} h = trans (·-congᵣ h) (E.app-quote (tracker f) (term x))

  module Necessitation {U} (u : Tm U) where
    module Unit = Terminal u

    necessitate-⊠ : Unit.one ⟶ X → Unit.one ⟶ ⊠ X
    map (necessitate-⊠ f) n _ = name (tracker f · u) (map f n tt) (tracks f n {m = u} {x = tt} tt)
    respects (necessitate-⊠ {X = X} f) n e = Eq.refl ,ₚ At.refl X n
    natural (necessitate-⊠ f) n _ = Eq.refl ,ₚ natural f n tt
    tracker (necessitate-⊠ f) = const · E.⌜ tracker f · u ⌝
    tracks (necessitate-⊠ f) n {m} _ = const-β (E.⌜ tracker f · u ⌝) m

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
    program₂ explicit-application = E.app-code
    tracks₂ explicit-application n {x = a} {y} h j =
      trans (·-congₗ (·-congᵣ h)) (trans (·-congᵣ j) (E.app-quote (term a) (term y)))

    explicit-K : ⊠ (X ⇒ᵃ Y) ⟶ (⊠ X ⇒ᵃ ⊠ Y)
    explicit-K = Abstraction.curry explicit-application

module Explicit (explicit : ExplicitQuotation Λ) where
  private module E = ExplicitQuotation explicit
  open Current E.quotation public

  unquoteᵃ : ⊠ X ⟶ X
  map unquoteᵃ n = value
  respects unquoteᵃ n = proj₂
  natural (unquoteᵃ {X = X}) n x = At.refl X n
  tracker unquoteᵃ = E.eval-code
  tracks (unquoteᵃ {X = X}) n {p} {name m x r} h = expand X n (trans (·-congᵣ h) (E.eval-quote m)) r

  duplicate : ⊠ X ⟶ ⊠ (⊠ X)
  map duplicate n x = name E.⌜ term x ⌝ x done
  respects duplicate n e = Eq.cong E.⌜_⌝ (proj₁ e) ,ₚ e
  natural (duplicate {X = X}) n x = Eq.refl ,ₚ Eq.refl ,ₚ At.refl X n
  tracker duplicate = E.dup-code
  tracks duplicate n {x = x} h = trans (·-congᵣ h) (E.dup-quote (term x))

module Implicit (quotation : Quotation Λ) where
  private module I = Quotation quotation

  □_ : Assembly A → Assembly (I.Box A)
  □ X = Named I.⌜_⌝ (Later X)

  implicit-map : X ⟶ Y → □ X ⟶ □ Y
  map (implicit-map f) zero x = name (tracker f · term x) tt tt
  map (implicit-map f) (suc n) (name m x r) = name (tracker f · m) (map f n x) (tracks f n r)
  respects (implicit-map f) zero (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ Eq.refl
  respects (implicit-map f) (suc n) (e ,ₚ d) = Eq.cong (tracker f ·_) e ,ₚ respects f n d
  natural (implicit-map f) zero x = Eq.refl ,ₚ Eq.refl
  natural (implicit-map f) (suc n) x = Eq.refl ,ₚ natural f n (value x)
  tracker (implicit-map f) = I.app-code · I.⌜ tracker f ⌝
  tracks (implicit-map f) zero {x = x} h = trans (·-congᵣ h) (I.app-quote (tracker f) (term x))
  tracks (implicit-map f) (suc n) {x = x} h = trans (·-congᵣ h) (I.app-quote (tracker f) (term x))

  module Distribution {A B} (X : Assembly A) (Y : Assembly B) where
    module H = Implication X Y

    implicit-application : Binary (□ (X ⇒ᵃ Y)) (□ X) (□ Y)
    run implicit-application zero a x = name (term a · term x) tt tt
    run implicit-application (suc n) (name f a t) (name m x r) =
      name (f · m) (H.apply-at a x) (H.apply-real a t r)
    resp₂ implicit-application zero (e ,ₚ _) (e′ ,ₚ _) = Eq.cong₂ _·_ e e′ ,ₚ Eq.refl
    resp₂ implicit-application (suc n) {x = a} {x′ = b} (e ,ₚ d) (e′ ,ₚ d′) =
      Eq.cong₂ _·_ e e′ ,ₚ H.apply-respects (value a) (value b) d d′
    natural₂ implicit-application zero a x = Eq.refl ,ₚ Eq.refl
    natural₂ implicit-application (suc n) a x = Eq.refl ,ₚ H.apply-natural n (value a) (value x)
    program₂ implicit-application = I.app-code
    tracks₂ implicit-application zero {x = a} {y} h j =
      trans (·-congₗ (·-congᵣ h)) (trans (·-congᵣ j) (I.app-quote (term a) (term y)))
    tracks₂ implicit-application (suc n) {x = a} {y} h j =
      trans (·-congₗ (·-congᵣ h)) (trans (·-congᵣ j) (I.app-quote (term a) (term y)))

    implicit-K : □ (X ⇒ᵃ Y) ⟶ (□ X ⇒ᵃ □ Y)
    implicit-K = Abstraction.curry implicit-application

  -- The GL axiom is a morphism on the implication assembly. At a successor,
  -- the quoted tracker comes with its action on every smaller stage.
  module Löb (fixed : IntensionalFixedPoints quotation) {A} (X : Assembly A) where
    private module F = IntensionalFixedPoints fixed
    module H = Implication (□ X) X

    Result : ∀ n → Tm (I.Box A ⇒ A) → Set
    Result n f = Σ (El X n) (Real X n (F.gfix f))

    solve : ∀ {n} (f : Tm (I.Box A ⇒ A)) (h : H.Actions n) → H.Tracks f h → Result n f
    solve f (first a) t = apply a x ,ₚ expand X zero (F.unfold f) (t {x = x} done)
      where x = name (F.gfix f) tt tt
    solve f (extend {n} h a) (t ,ₚ u) =
      apply a x ,ₚ expand X (suc n) (F.unfold f) (u {x = x} done)
      where
        previous-result = solve f h t
        x = name (F.gfix f) (proj₁ previous-result) (proj₂ previous-result)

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
    map löb zero (name f _ _) = name (F.gfix f) tt tt
    map löb (suc n) (name f a t) = name (F.gfix f) (proj₁ result) (proj₂ result)
      where result = solve f (H.actions a) t
    respects löb zero (e ,ₚ _) = Eq.cong F.gfix e ,ₚ Eq.refl
    respects löb (suc n) {name f a t} {name .f b u} (Eq.refl ,ₚ d) =
      Eq.refl ,ₚ solve-cong (H.actions a) (H.actions b) t u d
    natural löb zero x = Eq.refl ,ₚ Eq.refl
    natural löb (suc n) (name f (H.element (extend h a) c p r) t) = Eq.refl ,ₚ solve-down h a c t
    tracker löb = F.igfix A
    tracks löb zero {x = x} h = trans (·-congᵣ h) (F.igfix-quote (term x))
    tracks löb (suc n) {x = x} h = trans (·-congᵣ h) (F.igfix-quote (term x))

module Interactions (explicit : ExplicitQuotation Λ) (implicit : Quotation Λ)
  (bridge : QuotationConversions (ExplicitQuotation.quotation explicit) implicit) where
  private
    module E = ExplicitQuotation explicit
    module I = Quotation implicit
    module Conversions = QuotationConversions bridge
    module Programs = InteractionPrograms explicit implicit bridge
  open Explicit explicit using (⊠_; unquoteᵃ)
  open Implicit implicit using (□_; implicit-map)

  forget : ⊠ X ⟶ □ X
  map forget zero x = name (term x) tt tt
  map (forget {X = X}) (suc n) (name m x r) = name m (restrict X n x) (down X n r)
  respects forget zero (e ,ₚ _) = e ,ₚ Eq.refl
  respects (forget {X = X}) (suc n) (e ,ₚ d) = e ,ₚ restrict-cong X n d
  natural forget zero x = Eq.refl ,ₚ Eq.refl
  natural (forget {X = X}) (suc n) x = Eq.refl ,ₚ At.refl X n
  tracker forget = Conversions.forget
  tracks forget zero {x = x} h = trans (·-congᵣ h) (Conversions.forget-quote (term x))
  tracks forget (suc n) {x = x} h = trans (·-congᵣ h) (Conversions.forget-quote (term x))

  box-code : □ X ⟶ ⊠ (□ X)
  map box-code n x = name I.⌜ term x ⌝ x done
  respects box-code n e = Eq.cong I.⌜_⌝ (proj₁ e) ,ₚ e
  natural (box-code {X = X}) n x = Eq.refl ,ₚ At.refl (□ X) n {x = restrict (□ X) n x}
  tracker (box-code {A}) = Conversions.box-code A
  tracks (box-code {A}) n {x = x} h = trans (·-congᵣ h) (Conversions.box-code-quote (term x))

  code-box : □ X ⟶ □ (⊠ X)
  map code-box zero x = name E.⌜ term x ⌝ tt tt
  map code-box (suc n) (name m x r) = name E.⌜ m ⌝ (name m x r) done
  respects code-box zero (e ,ₚ _) = Eq.cong E.⌜_⌝ e ,ₚ Eq.refl
  respects code-box (suc n) e = Eq.cong E.⌜_⌝ (proj₁ e) ,ₚ e
  natural code-box zero x = Eq.refl ,ₚ Eq.refl
  natural (code-box {X = X}) (suc n) x = Eq.refl ,ₚ Eq.refl ,ₚ At.refl X n
  tracker (code-box {A}) = Conversions.code-box A
  tracks code-box zero {x = x} h = trans (·-congᵣ h) (Conversions.code-box-quote (term x))
  tracks code-box (suc n) {x = x} h = trans (·-congᵣ h) (Conversions.code-box-quote (term x))

  implicit-four : □ X ⟶ □ (□ X)
  implicit-four = forget ∘ box-code

  module Necessitation {U} (u : Tm U) where
    open Explicit.Necessitation explicit u using (module Unit; necessitate-⊠)

    necessitate-□ : Unit.one ⟶ X → Unit.one ⟶ □ X
    necessitate-□ f = forget ∘ necessitate-⊠ f

  swap-⊠□ : ⊠ (□ X) ⟶ □ (⊠ X)
  swap-⊠□ = code-box ∘ unquoteᵃ

  defer-unquote : □ (⊠ X) ⟶ ⊠ (□ X)
  defer-unquote = box-code ∘ implicit-map unquoteᵃ

  -- The round trip names eval-code · ⌜ m ⌝. Injectivity makes this redex observable.
  no-round-trip : ∀ {A} {X : Assembly A} (m : Tm A) → E.eval-code · E.⌜ m ⌝ Eq.≢ m
    → defer-unquote ∘ swap-⊠□ ≃ identity {X = ⊠ (□ X)} → ⊥
  no-round-trip {X = X} m distinct e =
    distinct (I.quote-injective (E.eval-code · E.⌜ m ⌝) m (proj₁ (e zero sample)))
    where
      sample : El (⊠ (□ X)) zero
      sample = name I.⌜ m ⌝ (name m tt tt) done

  -- The forward swap discards the outer name q that realises the inner box.
  no-swap-left-inverse : ∀ {A} {X : Assembly A} (m : Tm A) {q : Tm (I.Box A)}
    → q —↠ I.⌜ m ⌝ → q Eq.≢ I.⌜ m ⌝
    → (back : □ (⊠ X) ⟶ ⊠ (□ X)) → back ∘ swap-⊠□ ≃ identity → ⊥
  no-swap-left-inverse {X = X} m reduces distinct back inverse =
    distinct (Eq.trans (Eq.sym (proj₁ (inverse zero expanded))) (proj₁ (inverse zero canonical)))
    where
      canonical expanded : El (⊠ (□ X)) zero
      canonical = name I.⌜ m ⌝ (name m tt tt) done
      expanded = name _ (name m tt tt) reduces

  swap-tracker : ∀ {A} {X : Assembly A} → tracker (swap-⊠□ {X = X}) Eq.≡ Programs.swap-⊠□ A
  swap-tracker = Eq.refl

  defer-tracker : ∀ {A} {X : Assembly A} → tracker (defer-unquote {X = X}) Eq.≡ Programs.defer-unquote A
  defer-tracker = Eq.refl

  -- From explicit evidence for □X ⇒ X, Löb supplies □X. Box that result
  -- explicitly and apply the original evidence with explicit K.
  mixed-löb : Products Λ → IntensionalFixedPoints implicit → ⊠ (□ X ⇒ᵃ X) ⟶ ⊠ X
  mixed-löb {X = X} products fixed =
    evaluation {X = ⊠ (□ X)} {Y = ⊠ X} ∘
    pairing (Explicit.Distribution.explicit-K explicit (□ X) X)
            (box-code ∘ Implicit.Löb.löb implicit fixed X ∘ forget)
    where open import Structures.Assemblies.CartesianClosed Λ products

-- At stage zero, a closed realiser suffices to exhibit ⊠□empty.
module MixedReflection (explicit implicit : Quotation Λ) {A} (m : Tm A) where
  private
    open Current explicit using (⊠_)
    open Implicit implicit using (□_)
    module I = Quotation implicit

  empty : Assembly A
  Family.fiber (family empty) n = Eq.setoid ⊥
  Family.restrict (family empty) n ()
  Family.restrict-cong (family empty) n {()}
  Family.Real (family empty) n m ()
  Family.real-cong (family empty) n {x = ()}
  Family.expand (family empty) n {x = ()}
  Family.down (family empty) n {x = ()}
  cover empty n ()

  sample : El (⊠ (□ empty)) zero
  sample = name I.⌜ m ⌝ (name m tt tt) done

  no-mixed-reflection : (⊠ (□ empty) ⟶ empty) → ⊥
  no-mixed-reflection f = map f zero sample

  no-implicit-reflection : (□ empty ⟶ empty) → ⊥
  no-implicit-reflection f = map f zero (value sample)
