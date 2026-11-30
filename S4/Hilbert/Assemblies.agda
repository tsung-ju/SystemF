module S4.Hilbert.Assemblies where

open import S4.Assemblies public hiding (module Interpretation)
import S4.Assemblies as Base
open import S4.Hilbert.Logic as L using (Formula; ⊢_; □_; _⇒_; _∧_)
open import S4.Hilbert.SystemF using (Types; module Target)
import SystemF as F
import SelfInterpreter as BP
open import Structures using (Applicative)
open import SystemF.Applicative using (systemF)
private module App = Applicative systemF
open import Data.Product using (_,_; proj₁)
import Relation.Binary.PropositionalEquality as Eq
open import Relation.Binary.Bundles using (Setoid)
open Assembly
open _⟶_
private module Eqv {U} (X : Assembly U) = Setoid (values X)
private variable U V W : F.Type F.∅

private
  distribute : (X : Assembly U) (Y : Assembly V) (Z : Assembly W) →
    App.subst ⊩ ((X ⇒ᵃ Y ⇒ᵃ Z) ⇒ᵃ (X ⇒ᵃ Y) ⇒ᵃ X ⇒ᵃ Z)
  distribute X Y Z = unary (X ⇒ᵃ Y ⇒ᵃ Z) ((X ⇒ᵃ Y) ⇒ᵃ X ⇒ᵃ Z) App.subst at-f
    (λ e g x → e x (apply g x)) (λ { {f} {a} rf {g} {b} rg {m} rx →
      expand Z (App.subst-β f g m) (rf rx (rg rx)) })
    where
      at-f : El (X ⇒ᵃ Y ⇒ᵃ Z) → El ((X ⇒ᵃ Y) ⇒ᵃ X ⇒ᵃ Z)
      at-f a = proj₁ (binary (X ⇒ᵃ Y) X Z (App.subst F.· tracker a)
        (λ g x → apply (apply a x) (apply g x))
        (λ { {g} {g′} {x} {x′} eg ex → Eqv.trans Z (congruent a ex (apply g x))
          (congruent (apply a x′) (Eqv.trans Y (eg x) (congruent g′ ex))) })
        (λ { {g} {m} rg rx → expand Z (App.subst-β (tracker a) g m) (tracks a rx (rg rx)) }))

module Interpretation (types : Types) (atoms : ∀ p → Assembly (types p)) where
  open Target types
  open Base.Interpretation types atoms public

  -- The compiled proof realizes a value of the formula for every assignment
  -- of assemblies to atoms. Necessitation names this same compiled proof.
  soundness : ∀ {A} (d : ⊢ A) → compile d ⊩ ⟦ A ⟧
  soundness (L.k {A} {B}) = binary ⟦ A ⟧ ⟦ B ⟧ ⟦ A ⟧ App.const (λ x _ → x)
    (λ e _ → e) (λ { {m} {n} r _ → expand ⟦ A ⟧ (App.const-β m n) r })
  soundness (L.s {A} {B} {C}) = distribute ⟦ A ⟧ ⟦ B ⟧ ⟦ C ⟧
  soundness L.unit = unit-real
  soundness (L.pair {A} {B}) = pair-real {A} {B}
  soundness (L.fst {A} {B}) = fst-real {A} {B}
  soundness (L.snd {A} {B}) = snd-real {A} {B}
  soundness (L.K {A} {B}) = binary ⟦ □ (A ⇒ B) ⟧ ⟦ □ A ⟧ ⟦ □ B ⟧ BP.`K
    (λ { (f , a , rf) (m , x , rx) → (f F.· m) , apply a x , rf rx })
    (λ { {(_ , a , _)} {(_ , b , _)} {(_ , x , _)} (e , j) (h , l) →
      Eq.cong₂ F._·_ e h , Eqv.trans ⟦ B ⟧ (j x) (congruent b l) })
    (λ { {x = f , _} {m , _} h j → F.—↠-trans (App.app-cong (F.·-congᵣ h) j) (BP.`K-`quote f m) })
  soundness (L.T {A}) = eval-real {A}
  soundness (L.four {A}) = dup-real {A}
  soundness (L.nec d) = (compile d , soundness d) , F.done _
  soundness (f L.· x) with soundness f | soundness x
  ... | a , rf | b , rx = apply a b , rf rx
