module S4.Assemblies where

open import S4.Formula
open import SystemF.Applicative using (systemF)
open import Structures using (Applicative)
private module App = Applicative systemF
open import S4.SystemF using (Types; module Target)
import SystemF as F
import SystemF.Product as P
import SelfInterpreter as BP
open import Level using (0ℓ)
import Data.Unit.Base as Unit
import Data.Empty as Empty
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as Eq

private variable U V W : F.Type F.∅

-- An ordinary assembly over closed System F terms. Every value has a
-- realizer, and a program realizing it may be expanded by reduction.
record Assembly (U : F.Type F.∅) : Set₁ where
  field values : Setoid 0ℓ 0ℓ
  open Setoid values public using (_≈_) renaming (Carrier to El)
  field
    Real : F.Closed U → El → Set
    cover : ∀ x → Σ (F.Closed U) λ m → Real m x
    transport : ∀ {m x y} → x ≈ y → Real m x → Real m y
    expand : ∀ {m n x} → m F.—↠ n → Real n x → Real m x
open Assembly
private module Eqv {U} (X : Assembly U) = Setoid (values X)

empty-assembly : Assembly U
empty-assembly = record
  { values = Eq.setoid Empty.⊥ ; Real = λ _ ()
  ; cover = λ () ; transport = λ { {x = ()} } ; expand = λ { {x = ()} } }

infixr 4 _⟶_
record _⟶_ {U V} (X : Assembly U) (Y : Assembly V) : Set where
  constructor tracked
  field
    apply : El X → El Y
    congruent : ∀ {x y} → _≈_ X x y → _≈_ Y (apply x) (apply y)
    tracker : F.Closed (U F.⇒ V)
    tracks : ∀ {m x} → Real X m x → Real Y (tracker F.· m) (apply x)
open _⟶_

infixr 6 _⇒ᵃ_
-- Two tracked maps are equal when they agree on every value of the domain.
_⇒ᵃ_ : Assembly U → Assembly V → Assembly (U F.⇒ V)
values (X ⇒ᵃ Y) = record
  { Carrier = X ⟶ Y
  ; _≈_ = λ f g → ∀ x → _≈_ Y (apply f x) (apply g x)
  ; isEquivalence = record { refl = λ _ → Eqv.refl Y
      ; sym = λ e x → Eqv.sym Y (e x) ; trans = λ e d x → Eqv.trans Y (e x) (d x) } }
Real (X ⇒ᵃ Y) f g = ∀ {m x} → Real X m x → Real Y (f F.· m) (apply g x)
cover (X ⇒ᵃ Y) g = tracker g , tracks g
transport (X ⇒ᵃ Y) e r a = transport Y (e _) (r a)
expand (X ⇒ᵃ Y) h r a = expand Y (F.·-congₗ h) (r a)

private
  open import Data.Product.Relation.Binary.Pointwise.NonDependent using (×-setoid)

  unit : Assembly BP.`Id
  unit = record { values = Eq.setoid Unit.⊤ ; Real = λ _ _ → Unit.⊤
    ; cover = λ _ → BP.`id , Unit.tt ; transport = λ _ r → r ; expand = λ _ r → r }

  product : Assembly U → Assembly V → Assembly (U P.× V)
  product X Y = record
    { values = ×-setoid (values X) (values Y)
    ; Real = λ p xy → Real X (P.fst F.· p) (proj₁ xy) × Real Y (P.snd F.· p) (proj₂ xy)
    ; cover = λ { (x , y) → let m , r = cover X x
                                n , s = cover Y y
                            in P.pair m n , expand X (P.fst-β m n) r , expand Y (P.snd-β m n) s }
    ; transport = λ { (a , b) (r , s) → transport X a r , transport Y b s }
    ; expand = λ { h (r , s) → expand X (F.·-congᵣ h) r , expand Y (F.·-congᵣ h) s } }

-- A boxed value names one particular realizer of its underlying value.
□ᵃ : Assembly U → Assembly (BP.□ U)
□ᵃ {U} X = record
  { values = record
    { Carrier = Σ (F.Closed U) λ m → Σ (El X) (Real X m)
    ; _≈_ = λ { (m , x , _) (n , y , _) → m Eq.≡ n × Assembly._≈_ X x y }
    ; isEquivalence = record
      { refl = Eq.refl , Eqv.refl X
      ; sym = λ { (e , a) → Eq.sym e , Eqv.sym X a }
      ; trans = λ { (e , a) (f , b) → Eq.trans e f , Eqv.trans X a b } } }
  ; Real = λ q x → q F.—↠ BP.`quote (proj₁ x)
  ; cover = λ { (m , _) → BP.`quote m , F.done _ }
  ; transport = λ { (Eq.refl , _) r → r }
  ; expand = F.—↠-trans }

-- m ⊩ X means that m realizes some value of X.
infix 4 _⊩_
_⊩_ : F.Closed U → Assembly U → Set
m ⊩ X = Σ (El X) (Real X m)

-- A closed program and a tracking proof determine a map of assemblies.
unary : (X : Assembly U) (Y : Assembly V) (t : F.Closed (U F.⇒ V))
  (f : El X → El Y) → (∀ {x x′} → _≈_ X x x′ → _≈_ Y (f x) (f x′)) →
  (∀ {m x} → Real X m x → Real Y (t F.· m) (f x)) → t ⊩ (X ⇒ᵃ Y)
unary X Y t f cong rf = tracked f cong t rf , rf

binary : (X : Assembly U) (Y : Assembly V) (Z : Assembly W) (t : F.Closed (U F.⇒ V F.⇒ W))
  (f : El X → El Y → El Z) →
  (∀ {x x′ y y′} → _≈_ X x x′ → _≈_ Y y y′ → _≈_ Z (f x y) (f x′ y′)) →
  (∀ {m n x y} → Real X m x → Real Y n y → Real Z (t F.· m F.· n) (f x y)) →
  t ⊩ (X ⇒ᵃ Y ⇒ᵃ Z)
binary X Y Z t f cong tracks = unary X (Y ⇒ᵃ Z) t inner
  (λ e y → cong e (Eqv.refl Y)) (λ rx ry → tracks rx ry)
  where
    inner : El X → El (Y ⇒ᵃ Z)
    inner x with cover X x
    ... | m , r = proj₁ (unary Y Z (t F.· m) (f x) (cong (Eqv.refl X)) (tracks r))

module Interpretation (types : Types) (atoms : ∀ p → Assembly (types p)) where
  open Target types

  ⟦_⟧ : (A : Formula) → Assembly (ty A)
  ⟦ atom p ⟧ = atoms p
  ⟦ ⊤ ⟧ = unit
  ⟦ A ⇒ B ⟧ = ⟦ A ⟧ ⇒ᵃ ⟦ B ⟧
  ⟦ A ∧ B ⟧ = product ⟦ A ⟧ ⟦ B ⟧
  ⟦ □ A ⟧ = □ᵃ ⟦ A ⟧

  unit-real : BP.`id ⊩ ⟦ ⊤ ⟧
  unit-real = Unit.tt , Unit.tt

  pair-real : ∀ {A B} → P.pack ⊩ ⟦ A ⇒ B ⇒ A ∧ B ⟧
  pair-real {A} {B} = binary ⟦ A ⟧ ⟦ B ⟧ ⟦ A ∧ B ⟧ P.pack _,_ _,_
    (λ { {m} {n} r s → expand ⟦ A ∧ B ⟧ (P.pack-β m n)
      (expand ⟦ A ⟧ (P.fst-β m n) r , expand ⟦ B ⟧ (P.snd-β m n) s) })

  fst-real : ∀ {A B} → P.fst ⊩ ⟦ A ∧ B ⇒ A ⟧
  fst-real {A} {B} = unary ⟦ A ∧ B ⟧ ⟦ A ⟧ P.fst proj₁ proj₁ proj₁

  snd-real : ∀ {A B} → P.snd ⊩ ⟦ A ∧ B ⇒ B ⟧
  snd-real {A} {B} = unary ⟦ A ∧ B ⟧ ⟦ B ⟧ P.snd proj₂ proj₂ proj₂

  eval-real : ∀ {A} → BP.`unquote ⊩ ⟦ □ A ⇒ A ⟧
  eval-real {A} = unary ⟦ □ A ⟧ ⟦ A ⟧ BP.`unquote (λ x → proj₁ (proj₂ x)) proj₂
    (λ { {x = m , x , r} h → expand ⟦ A ⟧ (F.—↠-trans (F.·-congᵣ h) (BP.`unquote-`quote m)) r })

  dup-real : ∀ {A} → BP.`4 ⊩ ⟦ □ A ⇒ □ (□ A) ⟧
  dup-real {A} = unary ⟦ □ A ⟧ ⟦ □ (□ A) ⟧ BP.`4
    (λ x → BP.`quote (proj₁ x) , x , F.done _) (λ e → Eq.cong BP.`quote (proj₁ e) , e)
    (λ { {x = m , _} h → F.—↠-trans (F.·-congᵣ h) (BP.`4-`quote m) })
