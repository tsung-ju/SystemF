open import Structures using (Applicative; Products; Quotation; ExplicitQuotation;
  IntensionalFixedPoints; QuotationConversions; module ReductionReasoning)

module Bimodal.Hilbert.Assemblies (Λ : Applicative) (products : Products Λ)
  (explicit : ExplicitQuotation Λ) (implicit : Quotation Λ)
  (bridge : QuotationConversions (ExplicitQuotation.quotation explicit) implicit)
  (fixed : IntensionalFixedPoints implicit) {U} (u : Applicative.Tm Λ U) where

import Bimodal.Hilbert as H
open H using (E; I)
import Structures.Assemblies.CartesianClosed as CCC
open CCC Λ products using (module Curry; module P; pair-program-β)
import Data.Unit.Base as Unit
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product using () renaming (_,_ to _,ₚ_)
import Relation.Binary.PropositionalEquality as Eq
import Bimodal.Assemblies as Base
import Structures.Assemblies as Assemblies
import Structures.Assemblies.Modal as Modal
open Assemblies Λ using (_∘_; identity)
private module Mix = Modal.Interactions Λ explicit implicit bridge

open Base Λ products explicit implicit u public using (Object; obj; One; _⇒ᵒ_; _×ᵒ_; Box; _⇾_)
open Base Λ products explicit implicit u using
  (module Distribution; module Formulas; module EMod; module IMod;
   curry; first; second; apply; constant; distribute; K)
open Object using (ty; asm)

module Interpretation (atoms : ℕ → Object) where
  open Formulas atoms public
  module Asm = Assemblies Λ
  private
    module L = Applicative Λ
    module EQuote = ExplicitQuotation explicit
    module IQuote = Quotation implicit
    module Fp = IntensionalFixedPoints fixed

  -- A theorem has a global section and one closed program realising that
  -- section at every stage. Quotation records this particular program.
  record Evidence (X : Object) : Set where
    constructor evidence
    field
      program : L.Tm (ty X)
      section : One ⇾ X
      realises : ∀ n → Asm.Real (asm X) n program (Asm.map section n Unit.tt)
  open Evidence public

  private
    -- Embed a morphism as a theorem of implication with its original tracker.
    arrow : ∀ X Y → X ⇾ Y → Evidence (X ⇒ᵒ Y)
    arrow X Y f = evidence (Asm.tracker f) global tracked
      where
        global = curry {One} {X} {Y} (f ∘ second One X)
        tracked : ∀ n → Asm.Real (asm (X ⇒ᵒ Y)) n (Asm.tracker f) (Asm.map global n Unit.tt)
        tracked zero = Asm.tracks f zero
        tracked (suc n) = tracked n ,ₚ Asm.tracks f (suc n)

    mp : ∀ X Y → Evidence (X ⇒ᵒ Y) → Evidence X → Evidence Y
    mp X Y f x = evidence (program f L.· program x) (apply X Y (section f) (section x))
      (λ n → Asm.Implication.apply-real (asm X) (asm Y) (Asm.map (section f) n Unit.tt)
        (realises f n) (realises x n))

    quoted : ∀ X → Evidence X → One ⇾ Box E X
    Asm.map (quoted X p) n _ = Asm.name (program p) (Asm.map (section p) n Unit.tt) (realises p n)
    Asm.respects (quoted X p) n _ = Eq.refl ,ₚ Asm.At.refl (asm X) n
    Asm.natural (quoted X p) n _ = Eq.refl ,ₚ Asm.natural (section p) n Unit.tt
    Asm.tracker (quoted X p) = L.const L.· EQuote.⌜ program p ⌝
    Asm.tracks (quoted X p) n {m} _ = L.const-β EQuote.⌜ program p ⌝ m

    necessitate : ∀ q X → Evidence X → Evidence (Box q X)
    necessitate E X p = evidence EQuote.⌜ program p ⌝ (quoted X p) (λ _ → L.done)
    necessitate I X p = evidence IQuote.⌜ program p ⌝ (Mix.forget {X = asm X} ∘ quoted X p) tracks
      where
        tracks : ∀ n → Asm.Real (asm (Box I X)) n IQuote.⌜ program p ⌝
          (Asm.map (Mix.forget {X = asm X} ∘ quoted X p) n Unit.tt)
        tracks zero = L.done
        tracks (suc n) = L.done

    fixed-point : ∀ X → Evidence (Box I X ⇒ᵒ X) → Evidence X
    fixed-point X f = evidence m (section expanded)
      (λ n → Asm.expand (asm X) n (Fp.unfold (program f)) (realises expanded n))
      where
        m = Fp.gfix (program f)
        boxed = IMod.Löb.löb fixed (asm X) ∘ section (necessitate I (Box I X ⇒ᵒ X) f)
        named : ∀ n → Asm.Real (asm (Box I X)) n IQuote.⌜ m ⌝ (Asm.map boxed n Unit.tt)
        named zero = L.done
        named (suc n) = L.done
        self = evidence IQuote.⌜ m ⌝ boxed named
        expanded = mp (Box I X) X f self

  sound : ∀ {A} → H.⊢ A → Evidence ⟦ A ⟧
  sound (H.k {A} {B}) = arrow _ _ (constant ⟦ A ⟧ ⟦ B ⟧)
  sound (H.s {A} {B} {C}) = arrow _ _ (distribute ⟦ A ⟧ ⟦ B ⟧ ⟦ C ⟧)
  sound H.unit = evidence u identity (λ _ → Unit.tt)
  sound (H.pair {A} {B}) = arrow _ _ (curry {⟦ A ⟧} {⟦ B ⟧} {⟦ A ⟧ ×ᵒ ⟦ B ⟧} identity)
  sound (H.fst {A} {B}) = arrow _ _ (first ⟦ A ⟧ ⟦ B ⟧)
  sound (H.snd {A} {B}) = arrow _ _ (second ⟦ A ⟧ ⟦ B ⟧)
  sound (H.K {A} {B} q) = arrow _ _ (K q ⟦ A ⟧ ⟦ B ⟧)
  sound (H.eval {A}) = arrow _ _ (EMod.unquoteᵃ {X = asm ⟦ A ⟧})
  sound (H.four-E {A}) = arrow _ _ (EMod.duplicate {X = asm ⟦ A ⟧})
  sound (H.löb {A}) = arrow _ _ (IMod.Löb.löb fixed (asm ⟦ A ⟧))
  sound (H.forget {A}) = arrow _ _ (Mix.forget {X = asm ⟦ A ⟧})
  sound (H.box-code {A}) = arrow _ _ (Mix.box-code {X = asm ⟦ A ⟧})
  sound (H.code-box {A}) = arrow _ _ (Mix.code-box {X = asm ⟦ A ⟧})
  sound (H._·_ {A} {B} f x) = mp ⟦ A ⟧ ⟦ B ⟧ (sound f) (sound x)
  sound (H.nec {A} q p) = necessitate q ⟦ A ⟧ (sound p)
  sound (H.fix {A} f) = fixed-point ⟦ A ⟧ (sound f)

  denote : ∀ {A} → H.⊢ A → One ⇾ ⟦ A ⟧
  denote p = section (sound p)

  compile : ∀ {A} → H.⊢ A → L.Tm (ty ⟦ A ⟧)
  compile p = program (sound p)

  K-quote : ∀ {A B} q (f : H.⊢ A H.⇒ B) (x : H.⊢ A) →
    compile (H.K q H.· H.nec q f H.· H.nec q x) L.—↠ compile (H.nec q (f H.· x))
  K-quote E f x = EQuote.app-quote (compile f) (compile x)
  K-quote I f x = IQuote.app-quote (compile f) (compile x)

  -- A boxed argument can be any program realising the input name.
  löb-on-name : ∀ {A} (q : L.Tm (ty ⟦ H.□ (H.□ A H.⇒ A) ⟧))
    (f : L.Tm (ty ⟦ H.□ A H.⇒ A ⟧)) → q L.—↠ IQuote.⌜ f ⌝ →
    (compile (H.löb {A}) L.· q) L.—↠ IQuote.⌜ Fp.gfix f ⌝
  löb-on-name q f reaches = L.trans (L.·-congᵣ reaches) (Fp.igfix-quote f)

  löb-quote : ∀ {A} (f : H.⊢ H.□ A H.⇒ A) →
    compile (H.löb H.· H.nec I f) L.—↠ compile (H.nec I (H.fix f))
  löb-quote {A} f = löb-on-name {A} _ (compile f) L.done

  eval-quote : ∀ {A} (p : H.⊢ A) → compile (H.eval H.· H.nec E p) L.—↠ compile p
  eval-quote p = EQuote.eval-quote (compile p)

  four-E-quote : ∀ {A} (p : H.⊢ A) →
    compile (H.four-E H.· H.nec E p) L.—↠ compile (H.nec E (H.nec E p))
  four-E-quote p = EQuote.dup-quote (compile p)

  forget-quote : ∀ {A} (p : H.⊢ A) →
    compile (H.forget H.· H.nec E p) L.—↠ compile (H.nec I p)
  forget-quote p = QuotationConversions.forget-quote bridge (compile p)

  box-code-quote : ∀ {A} (p : H.⊢ A) →
    compile (H.box-code H.· H.nec I p) L.—↠ compile (H.nec E (H.nec I p))
  box-code-quote p = QuotationConversions.box-code-quote bridge (compile p)

  code-box-quote : ∀ {A} (p : H.⊢ A) →
    compile (H.code-box H.· H.nec I p) L.—↠ compile (H.nec I (H.nec E p))
  code-box-quote p = QuotationConversions.code-box-quote bridge (compile p)

  private
    open L using (_·_; _—↠_; trans; ·-congₗ; ·-congᵣ; app-cong)
    open Asm using (tracker)
    open ReductionReasoning Λ

    apply-β : ∀ {D} X Y (f : D ⇾ (X ⇒ᵒ Y)) (x : D ⇾ X) (e : L.Tm (ty D))
      {g v} → tracker f · e —↠ g → tracker x · e —↠ v → tracker (apply X Y f x) · e —↠ g · v
    apply-β X Y f x e {g} {v} rf rx =
      begin
        tracker (apply X Y f x) · e
      —↠⟨ L.compose-β _ _ e ⟩
        ev · (tracker (CCC.pairing Λ products f x) · e)
      —↠⟨ ·-congᵣ (pair-program-β f x e) ⟩
        ev · args
      —↠⟨ L.subst-β P.fst P.snd args ⟩
        (P.fst · args) · (P.snd · args)
      —↠⟨ app-cong (P.fst-β _ _) (P.snd-β _ _) ⟩
        (tracker f · e) · (tracker x · e)
      —↠⟨ app-cong rf rx ⟩
        g · v
      ∎
      where
        ev = L.subst · P.fst · P.snd
        args = P.pair (tracker f · e) (tracker x · e)

    distribute-β : ∀ D X Y f g x → tracker (distribute D X Y) · f · g · x —↠ f · x · (g · x)
    distribute-β D X Y f g x =
      begin
        tracker (distribute D X Y) · f · g · x
      —↠⟨ ·-congₗ (Curry.program-β {X = asm F₀} {asm G} inner f g) ⟩
        tracker inner · P.pair f g · x
      —↠⟨ Curry.program-β {X = asm (F₀ ×ᵒ G)} {asm D} body (P.pair f g) x ⟩
        tracker body · env
      —↠⟨ apply-β X Y fx gx env (apply-β D (X ⇒ᵒ Y) fun arg env get-f get-x)
                                (apply-β D X aux arg env get-g get-x) ⟩
        f · x · (g · x)
      ∎
      where
        open Distribution D X Y hiding (distribute)
        env = P.pair (P.pair f g) x
        get-x = P.snd-β (P.pair f g) x
        get-fg = P.fst-β (P.pair f g) x
        get-f = trans (L.compose-β P.fst P.fst env) (trans (·-congᵣ get-fg) (P.fst-β f g))
        get-g = trans (L.compose-β P.snd P.fst env) (trans (·-congᵣ get-fg) (P.snd-β f g))

    pair-β : ∀ X Y x y → compile (H.pair {X} {Y}) · x · y —↠ P.pair x y
    pair-β X Y x y = trans
      (Curry.program-β {X = asm ⟦ X ⟧} {asm ⟦ Y ⟧} {asm ⟦ X H.× Y ⟧} identity x y) (L.id-β _)

  compile-step : ∀ {A} {p r : H.⊢ A} → p H.—→ r → compile p L.—↠ compile r
  compile-step (H.β-k {A} {B} {x} {y}) =
    L.trans (Curry.program-β {X = asm ⟦ A ⟧} {asm ⟦ B ⟧} (first ⟦ A ⟧ ⟦ B ⟧) (compile x) (compile y)) (P.fst-β _ _)
  compile-step (H.β-s {A} {B} {C} {f} {g} {x}) =
    distribute-β ⟦ A ⟧ ⟦ B ⟧ ⟦ C ⟧ (compile f) (compile g) (compile x)
  compile-step (H.β-fst {A} {B} {x} {y}) =
    L.trans (L.·-congᵣ (pair-β A B (compile x) (compile y))) (P.fst-β _ _)
  compile-step (H.β-snd {A} {B} {x} {y}) =
    L.trans (L.·-congᵣ (pair-β A B (compile x) (compile y))) (P.snd-β _ _)
  compile-step (H.β-K {q = q} {f} {x}) = K-quote q f x
  compile-step (H.β-eval {x = x}) = eval-quote x
  compile-step (H.β-four-E {x = x}) = four-E-quote x
  compile-step (H.β-forget {x = x}) = forget-quote x
  compile-step (H.β-box-code {x = x}) = box-code-quote x
  compile-step (H.β-code-box {x = x}) = code-box-quote x
  compile-step (H.β-löb {f = f}) = löb-quote f
  compile-step (H.β-fix {f = f}) = Fp.unfold (compile f)
  compile-step (H.ξ-app₁ r) = L.·-congₗ (compile-step r)
  compile-step (H.ξ-app₂ r) = L.·-congᵣ (compile-step r)

  compile-steps : ∀ {A} {p r : H.⊢ A} → p H.—↠ r → compile p L.—↠ compile r
  compile-steps H.done = L.done
  compile-steps (H.step r rs) = L.trans (compile-step r) (compile-steps rs)

  private
    open Asm using (_≃_; module At; module Implication)

    apply-argument : ∀ X Y n (f : Asm.El (asm (X ⇒ᵒ Y)) n) {x y} → Asm.Equal (asm X) n x y →
      Asm.Equal (asm Y) n (Implication.apply-at (asm X) (asm Y) f x) (Implication.apply-at (asm X) (asm Y) f y)
    apply-argument X Y n f = Asm.congruent (Asm.latest (Implication.actions f))

    -- At a successor stage Löb stores the previous solution. Quoting the
    -- unfolded value restricts the current solution to that same stage.
    löb-name : ∀ X (f : Evidence (Box I X ⇒ᵒ X)) →
      (IMod.Löb.löb fixed (asm X) ∘ section (necessitate I (Box I X ⇒ᵒ X) f)) ≃
      section (necessitate I X (fixed-point X f))
    löb-name X f zero _ = Eq.refl ,ₚ Eq.refl
    löb-name X f (suc n) Unit.tt with Asm.map (section f) (suc n) Unit.tt | realises f (suc n)
    ... | Implication.element (Asm.extend h a) c p r | t =
      Eq.refl ,ₚ At.sym (asm X) n (IMod.Löb.solve-down fixed (asm X) h a c t)

  -- Equality of global sections compares their values at every stage.
  section-step : ∀ {A} {p r : H.⊢ A} → p H.—→ r → denote p ≃ denote r
  section-step (H.β-k {A}) zero _ = At.refl (asm ⟦ A ⟧) zero
  section-step (H.β-k {A}) (suc n) _ = At.refl (asm ⟦ A ⟧) (suc n)
  section-step (H.β-s {C = C}) zero _ = At.refl (asm ⟦ C ⟧) zero
  section-step (H.β-s {C = C}) (suc n) _ = At.refl (asm ⟦ C ⟧) (suc n)
  section-step (H.β-fst {A}) zero _ = At.refl (asm ⟦ A ⟧) zero
  section-step (H.β-fst {A}) (suc n) _ = At.refl (asm ⟦ A ⟧) (suc n)
  section-step (H.β-snd {B = B}) zero _ = At.refl (asm ⟦ B ⟧) zero
  section-step (H.β-snd {B = B}) (suc n) _ = At.refl (asm ⟦ B ⟧) (suc n)
  section-step (H.β-K {B = B} {q = E}) zero _ = Eq.refl ,ₚ At.refl (asm ⟦ B ⟧) zero
  section-step (H.β-K {B = B} {q = E}) (suc n) _ = Eq.refl ,ₚ At.refl (asm ⟦ B ⟧) (suc n)
  section-step (H.β-K {q = I}) zero _ = Eq.refl ,ₚ Eq.refl
  section-step (H.β-K {A} {B} {I} {f} {x}) (suc n) _ = Eq.refl ,ₚ At.sym (asm ⟦ B ⟧) n
    (Implication.apply-natural (asm ⟦ A ⟧) (asm ⟦ B ⟧) n
      (Asm.map (denote f) (suc n) Unit.tt) (Asm.map (denote x) (suc n) Unit.tt))
  section-step (H.β-eval {A}) zero _ = At.refl (asm ⟦ A ⟧) zero
  section-step (H.β-eval {A}) (suc n) _ = At.refl (asm ⟦ A ⟧) (suc n)
  section-step (H.β-four-E {A}) zero _ = Eq.refl ,ₚ Eq.refl ,ₚ At.refl (asm ⟦ A ⟧) zero
  section-step (H.β-four-E {A}) (suc n) _ = Eq.refl ,ₚ Eq.refl ,ₚ At.refl (asm ⟦ A ⟧) (suc n)
  section-step (H.β-forget {A}) zero _ = Eq.refl ,ₚ Eq.refl
  section-step (H.β-forget {A}) (suc n) _ = Eq.refl ,ₚ At.refl (asm ⟦ A ⟧) n
  section-step (H.β-box-code {A}) zero _ = Eq.refl ,ₚ Eq.refl ,ₚ Eq.refl
  section-step (H.β-box-code {A}) (suc n) _ = Eq.refl ,ₚ Eq.refl ,ₚ At.refl (asm ⟦ A ⟧) n
  section-step (H.β-code-box {A}) zero _ = Eq.refl ,ₚ Eq.refl
  section-step (H.β-code-box {A}) (suc n) _ = Eq.refl ,ₚ Eq.refl ,ₚ At.refl (asm ⟦ A ⟧) n
  section-step (H.β-löb {A} {f}) zero = löb-name ⟦ A ⟧ (sound f) zero
  section-step (H.β-löb {A} {f}) (suc n) = löb-name ⟦ A ⟧ (sound f) (suc n)
  section-step (H.β-fix {A} {f}) n x = apply-argument ⟦ H.□ A ⟧ ⟦ A ⟧ n
    (Asm.map (denote f) n x) (löb-name ⟦ A ⟧ (sound f) n x)
  section-step (H.ξ-app₁ {A} {B} {f} {g} h) n x = Implication.apply-respects (asm ⟦ A ⟧) (asm ⟦ B ⟧)
    (Asm.map (denote f) n x) (Asm.map (denote g) n x) (section-step h n x) (At.refl (asm ⟦ A ⟧) n)
  section-step (H.ξ-app₂ {A} {B} {f} h) n x = apply-argument ⟦ A ⟧ ⟦ B ⟧ n
    (Asm.map (denote f) n x) (section-step h n x)

  section-steps : ∀ {A} {p r : H.⊢ A} → p H.—↠ r → denote p ≃ denote r
  section-steps {A} H.done n x = At.refl (asm ⟦ A ⟧) n
  section-steps {A} (H.step h rs) n x = At.trans (asm ⟦ A ⟧) n (section-step h n x) (section-steps rs n x)

  section-conversion : ∀ {A} {p r : H.⊢ A} → p H.≈ r → denote p ≃ denote r
  section-conversion {A} H.same n x = At.refl (asm ⟦ A ⟧) n
  section-conversion {A} (H.forward h e) n x =
    At.trans (asm ⟦ A ⟧) n (section-step h n x) (section-conversion e n x)
  section-conversion {A} (H.backward h e) n x =
    At.trans (asm ⟦ A ⟧) n (At.sym (asm ⟦ A ⟧) n (section-step h n x)) (section-conversion e n x)
