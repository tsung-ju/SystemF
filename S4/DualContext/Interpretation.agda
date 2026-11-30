module S4.DualContext.Interpretation where

open import S4.DualContext.Syntax

private variable A B C U : Formula

module Operators where
  data Constant : Formula → Set where
    identity : Constant (A ⇒ A)
    unit : Constant ⊤
    pair : Constant (A ⇒ B ⇒ A ∧ B)
    fst : Constant (A ∧ B ⇒ A)
    snd : Constant (A ∧ B ⇒ B)
    eval : Constant (□ A ⇒ A)
    dup : Constant (□ A ⇒ □ (□ A))

  -- Binary System F term constructors. The unused second argument of 'constant'
  -- lets all operators share the same substitution and quotation laws.
  data Op : Formula → Formula → Formula → Set where
    apply : Op (A ⇒ B) A B
    constant : Op A ⊤ (U ⇒ A)
    under : Op A B C → Op (U ⇒ A) (U ⇒ B) (U ⇒ C)
    quoted : Op A B C → Op (□ A) (□ B) (□ C)

private module O = Operators

-- Interpret ordinary applications and literal quotation separately. A box
-- body is interpreted using only its modal environment.
record Applicative : Set₁ where
  field
    El : Formula → Set
    lit : O.Constant A → El A
    op : O.Op A B C → El A → El B → El C
open Applicative public

app : (D : Applicative) → El D (A ⇒ B) → El D A → El D B
app D = op D O.apply

record Quoting : Set₁ where
  field
    base : Applicative
    quot : El base A → El base (□ A)
open Quoting public

-- An open body is independent of its latest variable or gives a function of it.
-- Under a source binder, operators build native System F lambda bodies.
data Open (D : Applicative) (U : Formula) (A : Formula) : Set where
  const : El D A → Open D U A
  uses : El D (U ⇒ A) → Open D U A

abstract₁ : {D : Applicative} → Open D U A → El D (U ⇒ A)
abstract₁ {D = D} (const a) = op D O.constant a (lit D O.unit)
abstract₁ (uses f) = f

lift-op : {D : Applicative} (o : O.Op A B C) → Open D U A → Open D U B → Open D U C
lift-op {D = D} o (const f) (const x) = const (op D o f x)
lift-op {D = D} o f x = uses (op D (O.under o) (abstract₁ f) (abstract₁ x))

ordinary : Applicative → Formula → Applicative
ordinary D U = record { El = Open D U ; lit = λ d → const (lit D d) ; op = lift-op }

fresh : {D : Applicative} → Open D A A
fresh {D = D} = uses (lit D O.identity)

-- Polynomials in one modal variable. Keeping an independent subtree intact
-- ensures that a later substitution can insert its exact program.
data Body (R : Quoting) (U : Formula) : Formula → Set where
  fixed : El (base R) A → Body R U A
  hole : Body R U U
  node : O.Op A B C → Body R U A → Body R U B → Body R U C
  boxed : Body R U A → Body R U (□ A)

body-op : {R : Quoting} (o : O.Op A B C) → Body R U A → Body R U B → Body R U C
body-op {R = R} o (fixed f) (fixed x) = fixed (op (base R) o f x)
body-op o f x = node o f x

body-box : {R : Quoting} → Body R U A → Body R U (□ A)
body-box {R = R} (fixed m) = fixed (quot R m)
body-box b = boxed b

modal : Quoting → Formula → Quoting
modal R U = record { base = record { El = Body R U ; lit = λ d → fixed (lit (base R) d) ; op = body-op }; quot = body-box }

Map : Applicative → Applicative → Set
Map D E = ∀ {A} → El D A → El E A

-- At run time the let-bound variable contains a box. Code generation uses
-- its contents at one quotation and duplicates them at the next quotation.
module Bind {R : Quoting} {D : Applicative} (embed : Map (base R) D) {U : Formula} where
  private E = ordinary D (□ U)

  code : Body R U A → El E (□ A)
  code (fixed m) = const (embed (quot R m))
  code hole = fresh
  code (node o f x) = op E (O.quoted o) (code f) (code x)
  code (boxed b) = app E (lit E O.dup) (code b)

  run : Body R U A → El E A
  run (fixed m) = const (embed m)
  run hole = app E (lit E O.eval) fresh
  run (node o f x) = op E o (run f) (run x)
  run (boxed b) = code b

private variable Δ Γ : Ctx

interpret : (R : Quoting) (D : Applicative) → Map (base R) D →
  Env Δ (El (base R)) → Env Γ (El D) → Δ ؛ Γ ⊢ A → El D A
interpret R D e μ γ (var x) = γ x
interpret R D e μ γ (mvar u) = e (μ u)
interpret R D e μ γ unit = lit D O.unit
interpret R D e μ γ (pair t u) = app D (app D (lit D O.pair) (interpret R D e μ γ t)) (interpret R D e μ γ u)
interpret R D e μ γ (fst t) = app D (lit D O.fst) (interpret R D e μ γ t)
interpret R D e μ γ (snd t) = app D (lit D O.snd) (interpret R D e μ γ t)
interpret R D e μ γ (f · x) = app D (interpret R D e μ γ f) (interpret R D e μ γ x)
interpret R D e μ γ (lam {A = A} t) = abstract₁ (interpret R (ordinary D A) (λ m → const (e m)) μ
  (extend (λ x → const (γ x)) fresh) t)
interpret R D e μ γ (box t) = e (quot R (interpret R (base R) (λ m → m) μ (λ ()) t))
interpret R D e μ γ (letbox {A = A} p t) = app D (abstract₁ (interpret (modal R A) (ordinary D (□ A))
  (Bind.run {R = R} {D} e) (extend (λ u → fixed (μ u)) hole) (λ x → const (γ x)) t)) (interpret R D e μ γ p)
