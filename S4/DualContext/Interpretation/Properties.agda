module S4.DualContext.Interpretation.Properties where

open import S4.DualContext.Syntax
open import S4.DualContext.Interpretation
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; cong₂; trans; sym)
private module O = Operators

private variable A B C U : Formula

record Simulation (D E : Applicative) : Set₁ where
  field
    Rel : ∀ {A} → El D A → El E A → Set
    literal : (h : O.Constant A) → Rel (lit D h) (lit E h)
    operation : (o : O.Op A B C) → ∀ {f g x y} → Rel f g → Rel x y → Rel (op D o f x) (op E o g y)
open Simulation public

apply : ∀ {D E} (d : Simulation D E) {f g x y} → Rel d {A ⇒ B} f g → Rel d x y → Rel d (app D f x) (app E g y)
apply d = operation d O.apply

record ModalSimulation (R S : Quoting) : Set₁ where
  field
    plain : Simulation (base R) (base S)
    quoted : ∀ {m n} → Rel plain {A} m n → Rel plain (quot R m) (quot S n)
open ModalSimulation public

data OpenRel {D E} (d : Simulation D E) {U} : ∀ {A} → Open D U A → Open E U A → Set where
  static : ∀ {m n} → Rel d {A} m n → OpenRel d (const m) (const n)
  function : ∀ {m n} → Rel d {U ⇒ A} m n → OpenRel d (uses m) (uses n)

abstract-rel : ∀ {D E} {d : Simulation D E} {f : Open D U A} {g} → OpenRel d f g → Rel d (abstract₁ f) (abstract₁ g)
abstract-rel {d = d} (static a) = operation d O.constant a (literal d O.unit)
abstract-rel (function f) = f

open-rel : ∀ {D E} (d : Simulation D E) U → Simulation (ordinary D U) (ordinary E U)
Rel (open-rel d U) = OpenRel d
literal (open-rel d U) h = static (literal d h)
operation (open-rel d U) o (static f) (static x) = static (operation d o f x)
operation (open-rel d U) o f@(static _) x@(function _) = function (operation d (O.under o) (abstract-rel f) (abstract-rel x))
operation (open-rel d U) o f@(function _) x = function (operation d (O.under o) (abstract-rel f) (abstract-rel x))

data BodyRel {R S} (r : ModalSimulation R S) {U} : ∀ {A} → Body R U A → Body S U A → Set where
  known : ∀ {x y} → Rel (plain r) {A} x y → BodyRel r (fixed x) (fixed y)
  bound : BodyRel r hole hole
  call : (o : O.Op A B C) → ∀ {f g x y} → BodyRel r {U} f g → BodyRel r x y → BodyRel r (node o f x) (node o g y)
  seal : ∀ {x y} → BodyRel r {U} {A} x y → BodyRel r (boxed x) (boxed y)

body-rel : ∀ {R S} (r : ModalSimulation R S) U → ModalSimulation (modal R U) (modal S U)
Rel (plain (body-rel r U)) = BodyRel r
literal (plain (body-rel r U)) h = known (literal (plain r) h)
operation (plain (body-rel r U)) o (known f) (known x) = known (operation (plain r) o f x)
operation (plain (body-rel r U)) o f@(known _) bound = call o f bound
operation (plain (body-rel r U)) o f@(known _) x@(call _ _ _) = call o f x
operation (plain (body-rel r U)) o f@(known _) x@(seal _) = call o f x
operation (plain (body-rel r U)) o bound x = call o bound x
operation (plain (body-rel r U)) o f@(call _ _ _) x = call o f x
operation (plain (body-rel r U)) o f@(seal _) x = call o f x
quoted (body-rel r U) (known x) = known (quoted r x)
quoted (body-rel r U) bound = seal bound
quoted (body-rel r U) x@(call _ _ _) = seal x
quoted (body-rel r U) x@(seal _) = seal x

module _ {R S D E} (r : ModalSimulation R S) (d : Simulation D E)
  {e : Map (base R) D} {e′ : Map (base S) E}
  (emb : ∀ {A x y} → Rel (plain r) {A} x y → Rel d (e x) (e′ y)) {U : Formula} where
  private
    module L = Bind {R = R} {D} e {U}
    module R′ = Bind {R = S} {E} e′ {U}
    o = open-rel d (□ U)

  code-rel : ∀ {A x y} → BodyRel r {U} {A} x y → Rel o (L.code x) (R′.code y)
  code-rel (known h) = static (emb (quoted r h))
  code-rel bound = function (literal d O.identity)
  code-rel (call k f x) = operation o (O.quoted k) (code-rel f) (code-rel x)
  code-rel (seal h) = apply o (literal o O.dup) (code-rel h)

  run-rel : ∀ {A x y} → BodyRel r {U} {A} x y → Rel o (L.run x) (R′.run y)
  run-rel (known h) = static (emb h)
  run-rel bound = apply o (literal o O.eval) (function (literal d O.identity))
  run-rel (call k f x) = operation o k (run-rel f) (run-rel x)
  run-rel (seal h) = code-rel h

-- Related environments and operations give related interpretations, including
-- after renaming either context. At a box the relation must preserve names.
simulate : ∀ {R S D E Δ Γ Δ′ Γ′} (r : ModalSimulation R S) (d : Simulation D E)
  {e : Map (base R) D} {e′ : Map (base S) E}
  (emb : ∀ {A x y} → Rel (plain r) {A} x y → Rel d (e x) (e′ y))
  (α : Ren Δ Δ′) (β : Ren Γ Γ′)
  {μ : Env Δ (El (base R))} {ν : Env Δ′ (El (base S))} {γ : Env Γ (El D)} {δ : Env Γ′ (El E)} →
  (∀ {A} (u : Δ ∋ A) → Rel (plain r) (μ u) (ν (α u))) → (∀ {A} (x : Γ ∋ A) → Rel d (γ x) (δ (β x))) →
  (t : Δ ؛ Γ ⊢ A) → Rel d (interpret R D e μ γ t) (interpret S E e′ ν δ (rename α β t))
simulate r d e α β m v (var x) = v x
simulate r d e α β m v (mvar u) = e (m u)
simulate r d e α β m v unit = literal d O.unit
simulate r d e α β m v (pair t u) = apply d (apply d (literal d O.pair) (simulate r d e α β m v t)) (simulate r d e α β m v u)
simulate r d e α β m v (fst t) = apply d (literal d O.fst) (simulate r d e α β m v t)
simulate r d e α β m v (snd t) = apply d (literal d O.snd) (simulate r d e α β m v t)
simulate r d e α β m v (f · x) = apply d (simulate r d e α β m v f) (simulate r d e α β m v x)
simulate r d e α β m v (lam t) = abstract-rel (simulate r (open-rel d _) (λ h → static (e h)) α (lift β) m
  (λ { Z → function (literal d O.identity) ; (S x) → static (v x) }) t)
simulate r d e α β m v (box t) = e (quoted r (simulate r (plain r) (λ h → h) α (λ ()) m (λ ()) t))
simulate r d e α β m v (letbox p t) = apply d (abstract-rel (simulate (body-rel r _) (open-rel d _) (run-rel r d e) (lift α) β
  (λ { Z → bound ; (S u) → known (m u) }) (λ x → static (v x)) t)) (simulate r d e α β m v p)

fundamental : ∀ {R S D E Δ Γ} (r : ModalSimulation R S) (d : Simulation D E)
  {e : Map (base R) D} {e′ : Map (base S) E}
  (emb : ∀ {A x y} → Rel (plain r) {A} x y → Rel d (e x) (e′ y))
  {μ : Env Δ (El (base R))} {ν : Env Δ (El (base S))} {γ : Env Γ (El D)} {δ : Env Γ (El E)} →
  (∀ {A} (u : Δ ∋ A) → Rel (plain r) (μ u) (ν u)) → (∀ {A} (x : Γ ∋ A) → Rel d (γ x) (δ x)) →
  (t : Δ ؛ Γ ⊢ A) → Rel d (interpret R D e μ γ t) (interpret S E e′ ν δ t)
fundamental {R = R} {S} {D} {E} r d {e} {e′} emb {μ} {ν} {γ} {δ} m v t =
  Eq.subst (λ u → Rel d (interpret R D e μ γ t) (interpret S E e′ ν δ u)) (SubstitutionLaws.identity-renaming t)
    (simulate r d emb (λ u → u) (λ x → x) m v t)

graph-id : (D : Applicative) → Simulation D D
Rel (graph-id D) = _≡_
literal (graph-id D) h = refl
operation (graph-id D) o refl refl = refl

graph-modal-id : (R : Quoting) → ModalSimulation R R
plain (graph-modal-id R) = graph-id (base R)
quoted (graph-modal-id R) refl = refl

private
  graph-const : (D : Applicative) (U : Formula) → Simulation D (ordinary D U)
  Rel (graph-const D U) x y = const x ≡ y
  literal (graph-const D U) h = refl
  operation (graph-const D U) o refl refl = refl

  graph-fixed : (R : Quoting) (U : Formula) → ModalSimulation R (modal R U)
  Rel (plain (graph-fixed R U)) x y = fixed x ≡ y
  literal (plain (graph-fixed R U)) h = refl
  operation (plain (graph-fixed R U)) o refl refl = refl
  quoted (graph-fixed R U) refl = refl

-- Renaming amounts to looking the same variables up in the new environments.
interpret-rename : ∀ {Δ Γ Δ′ Γ′} (R : Quoting) (D : Applicative) (e : Map (base R) D)
  (α : Ren Δ Δ′) (β : Ren Γ Γ′) {μ : Env Δ (El (base R))} {ν : Env Δ′ (El (base R))}
  {γ : Env Γ (El D)} {δ : Env Γ′ (El D)} →
  (∀ {T} (u : Δ ∋ T) → μ u ≡ ν (α u)) → (∀ {T} (x : Γ ∋ T) → γ x ≡ δ (β x)) →
  (t : Δ ؛ Γ ⊢ A) → interpret R D e μ γ t ≡ interpret R D e ν δ (rename α β t)
interpret-rename R D e = simulate (graph-modal-id R) (graph-id D) {e = e} {e′ = e} (cong e)

record Hom {D E} (e : Map D E) : Set where
  field
    lit-hom : ∀ {A} h → e (lit D {A} h) ≡ lit E h
    op-hom : ∀ {A B C} (o : O.Op A B C) f x → e (op D o f x) ≡ op E o (e f) (e x)
open Hom

id-hom : ∀ D → Hom {D} {D} (λ a → a)
id-hom D = record { lit-hom = λ _ → refl ; op-hom = λ _ _ _ → refl }

private
  graph : ∀ {D E} {e : Map D E} → Hom {D} {E} e → Simulation D E
  Rel (graph {e = e} h) x y = e x ≡ y
  literal (graph h) = lit-hom h
  operation (graph h) o refl refl = op-hom h o _ _

  lift-hom : ∀ {D E} {e : Map D E} → Hom {D} {E} e → ∀ U → Hom {D} {ordinary E U} (λ a → const (e a))
  lit-hom (lift-hom h U) c = cong const (lit-hom h c)
  op-hom (lift-hom h U) o f x = cong const (op-hom h o f x)

  bind-hom : ∀ {R D} {e : Map (base R) D} → Hom {base R} {D} e → ∀ U →
    Hom {base (modal R U)} {ordinary D (□ U)} (Bind.run {R = R} {D} e)
  lit-hom (bind-hom h U) c = cong const (lit-hom h c)
  op-hom (bind-hom h U) o (fixed f) (fixed x) = cong const (op-hom h o f x)
  op-hom (bind-hom h U) o (fixed f) hole = refl
  op-hom (bind-hom h U) o (fixed f) (node k x y) = refl
  op-hom (bind-hom h U) o (fixed f) (boxed x) = refl
  op-hom (bind-hom h U) o hole x = refl
  op-hom (bind-hom h U) o (node k f g) x = refl
  op-hom (bind-hom h U) o (boxed f) x = refl

-- Ordinary substitutions supply run-time computations. Modal substitutions
-- supply programs evaluated with an empty ordinary context, even inside box.
interpret-subst : ∀ {Δ Γ Δ′ Γ′} (R : Quoting) (D : Applicative) (e : Map (base R) D) → Hom {base R} {D} e →
  (α : Env Δ (Δ′ ؛ ε ⊢_)) (β : Env Γ (Δ′ ؛ Γ′ ⊢_)) {μ : Env Δ (El (base R))} {ν : Env Δ′ (El (base R))}
  {γ : Env Γ (El D)} {δ : Env Γ′ (El D)} →
  (∀ {T} (u : Δ ∋ T) → μ u ≡ interpret R (base R) (λ a → a) ν (λ ()) (α u)) →
  (∀ {T} (x : Γ ∋ T) → γ x ≡ interpret R D e ν δ (β x)) → (t : Δ ؛ Γ ⊢ A) →
  interpret R D e μ γ t ≡ interpret R D e ν δ (subst α β t)
interpret-subst R D e h α β m v (var x) = v x
interpret-subst R D e h α β m v (mvar u) = trans (cong e (m u))
  (simulate (graph-modal-id R) (graph h) {e = λ a → a} {e′ = e} (cong e)
    (λ u → u) (λ ()) (λ _ → refl) (λ ()) (α u))
interpret-subst R D e h α β m v unit = refl
interpret-subst R D e h α β m v (pair t u) = cong₂ (λ x y → app D (app D (lit D _) x) y)
  (interpret-subst R D e h α β m v t) (interpret-subst R D e h α β m v u)
interpret-subst R D e h α β m v (fst t) = cong (app D (lit D _)) (interpret-subst R D e h α β m v t)
interpret-subst R D e h α β m v (snd t) = cong (app D (lit D _)) (interpret-subst R D e h α β m v t)
interpret-subst R D e h α β m v (f · x) = cong₂ (app D) (interpret-subst R D e h α β m v f) (interpret-subst R D e h α β m v x)
interpret-subst R D e h α β m v (lam t) = cong abstract₁ (interpret-subst R (ordinary D _) (λ a → const (e a)) (lift-hom h _)
  α _ m (λ { Z → refl ; (S x) → trans (cong const (v x))
    (simulate (graph-modal-id R) (graph-const D _) (λ { refl → refl })
      (λ u → u) S_ (λ _ → refl) (λ _ → refl) (β x)) }) t)
interpret-subst R D e h α β m v (box t) = cong (λ a → e (quot R a)) (interpret-subst R (base R) (λ a → a) (id-hom _) α _ m (λ ()) t)
interpret-subst R D e h α β m v (letbox p t) = cong₂ (λ b a → app D (abstract₁ b) a)
  (interpret-subst (modal R _) (ordinary D _) (Bind.run e) (bind-hom h _) _ _
    (λ { Z → refl ; (S u) → trans (cong fixed (m u))
      (simulate (graph-fixed R _) (plain (graph-fixed R _)) {e = λ a → a} {e′ = λ a → a} (λ p → p)
        S_ (λ ()) (λ _ → refl) (λ ()) (α u)) })
    (λ x → trans (cong const (v x))
      (simulate (graph-fixed R _) (graph-const D _) (λ { refl → refl })
        S_ (λ y → y) (λ _ → refl) (λ _ → refl) (β x))) t)
  (interpret-subst R D e h α β m v p)
