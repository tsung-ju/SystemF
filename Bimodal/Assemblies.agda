open import Structures using (Applicative; Products; Quotation; ExplicitQuotation)

module Bimodal.Assemblies (Λ : Applicative) (products : Products Λ)
  (explicit : ExplicitQuotation Λ) (implicit : Quotation Λ)
  {U} (u : Applicative.Tm Λ U) where

import Bimodal.Formula as F
open F using (Mode; E; I)
import Structures.Assemblies as Assemblies
import Structures.Assemblies.CartesianClosed as CCC
import Structures.Assemblies.Modal as Modal
open Assemblies Λ using (Assembly; _⟶_; _⇒ᵃ_; _∘_; module Terminal)
open CCC Λ products
open import Data.Nat.Base using (ℕ)

module T = Terminal u
module EMod = Modal.Explicit Λ explicit
module IMod = Modal.Implicit Λ implicit

record Object : Set₁ where
  constructor obj
  field
    ty : Applicative.Ty Λ
    asm : Assembly ty
open Object

infixr 6 _⇒ᵒ_
infixr 7 _×ᵒ_
_⇒ᵒ_ _×ᵒ_ : Object → Object → Object
X ⇒ᵒ Y = obj _ (asm X ⇒ᵃ asm Y)
X ×ᵒ Y = obj _ (asm X ×ᵃ asm Y)

Box : Mode → Object → Object
Box E X = obj _ (EMod.⊠ asm X)
Box I X = obj _ (IMod.□ asm X)

One : Object
One = obj _ T.one

infix 4 _⇾_
_⇾_ : Object → Object → Set
X ⇾ Y = asm X ⟶ asm Y

private variable X Y Z : Object

curry : (X ×ᵒ Y) ⇾ Z → X ⇾ (Y ⇒ᵒ Z)
curry {X} {Y} {Z} = Exponential.curry (asm X) (asm Y) (asm Z)

first : (X Y : Object) → (X ×ᵒ Y) ⇾ X
first X Y = π₁ {X = asm X} {Y = asm Y}

second : (X Y : Object) → (X ×ᵒ Y) ⇾ Y
second X Y = π₂ {X = asm X} {Y = asm Y}

apply : ∀ {D} (X Y : Object) → D ⇾ (X ⇒ᵒ Y) → D ⇾ X → D ⇾ Y
apply X Y f x = evaluation {X = asm X} {Y = asm Y} ∘ pairing f x

constant : (X Y : Object) → X ⇾ (Y ⇒ᵒ X)
constant X Y = curry {X} {Y} {X} (first X Y)

module Distribution (D X Y : Object) where
  F₀ = D ⇒ᵒ X ⇒ᵒ Y
  G = D ⇒ᵒ X
  fg = first (F₀ ×ᵒ G) D
  arg = second (F₀ ×ᵒ G) D
  fun = first F₀ G ∘ fg
  aux = second F₀ G ∘ fg
  fx = apply D (X ⇒ᵒ Y) fun arg
  gx = apply D X aux arg
  body = apply X Y fx gx
  inner = curry {F₀ ×ᵒ G} {D} {Y} body
  distribute = curry {F₀} {G} {D ⇒ᵒ Y} inner

distribute = Distribution.distribute

K : ∀ q (X Y : Object) → Box q (X ⇒ᵒ Y) ⇾ (Box q X ⇒ᵒ Box q Y)
K E X Y = EMod.Distribution.explicit-K (asm X) (asm Y)
K I X Y = IMod.Distribution.implicit-K (asm X) (asm Y)

module Formulas (atoms : ℕ → Object) where
  ⟦_⟧ : F.Ty → Object
  ⟦ F.atom n ⟧ = atoms n
  ⟦ F.⊤ ⟧ = One
  ⟦ A F.⇒ B ⟧ = ⟦ A ⟧ ⇒ᵒ ⟦ B ⟧
  ⟦ A F.× B ⟧ = ⟦ A ⟧ ×ᵒ ⟦ B ⟧
  ⟦ F.Box q A ⟧ = Box q ⟦ A ⟧
