module S4.DualContext.Assemblies where

open import S4.DualContext.Syntax hiding (plug) renaming (_,_ to _,ᶜ_)
open import S4.DualContext.Interpretation
open import S4.DualContext.Interpretation.Properties
open import S4.DualContext.SystemF
private module O = Operators
import S4.Assemblies as Base
open Base using (Assembly; _⊩_)
import SystemF as F
import SelfInterpreter as BP
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_; refl; cong; sym; trans)

module Model (types : Types) (atoms : ∀ p → Assembly (types p)) where
  open Target types
  open Base.Interpretation types atoms
  -- A point carries both the program and the assembly value it realizes.
  record Point (A : Formula) : Set where
    constructor point
    field
      name : F.Closed (ty A)
      val : Assembly.El ⟦ A ⟧
      realizes : Assembly.Real ⟦ A ⟧ name val
  open Point public

  no-points : Env ε Point
  no-points ()

  -- Realizers of the compiler primitives in the common S4 assembly.
  private
    module _ where
      open Base using (unary; tracked)
      open Base.Assembly renaming (El to Carrier)
      open Base._⟶_ renaming (apply to apply-map; tracker to map-tracker)
      private
        variable A B C : Formula
        module V (A : Formula) = Setoid (values ⟦ A ⟧)

      constant-real : (c : O.Constant A) → constant-term c ⊩ ⟦ A ⟧
      constant-real (O.identity {A}) = unary ⟦ A ⟧ ⟦ A ⟧ (constant-term (O.identity {A})) (λ x → x) (λ h → h)
        (λ r → expand ⟦ A ⟧ (F.step _ F.β-ƛ (F.done _)) r)
      constant-real O.unit = unit-real
      constant-real (O.pair {A} {B}) = pair-real {A} {B}
      constant-real (O.fst {A} {B}) = fst-real {A} {B}
      constant-real (O.snd {A} {B}) = snd-real {A} {B}
      constant-real (O.eval {A}) = eval-real {A}
      constant-real (O.dup {A}) = dup-real {A}

      record Meaning {A B C} (o : O.Op A B C) : Set where
        field
          act : Carrier ⟦ A ⟧ → Carrier ⟦ B ⟧ → Carrier ⟦ C ⟧
          resp : ∀ {a a′ b b′} → _≈_ ⟦ A ⟧ a a′ → _≈_ ⟦ B ⟧ b b′ → _≈_ ⟦ C ⟧ (act a b) (act a′ b′)
          track : ∀ {m n a b} → Real ⟦ A ⟧ m a → Real ⟦ B ⟧ n b → Real ⟦ C ⟧ (emit o m n) (act a b)
      open Meaning public

      meaning : (o : O.Op A B C) → Meaning o
      act (meaning O.apply) = apply-map
      resp (meaning (O.apply {B = B})) {a′ = g} {b = x} e h = V.trans B (e x) (congruent g h)
      track (meaning O.apply) rf rx = rf rx

      act (meaning (O.constant {A} {U})) a _ with cover ⟦ A ⟧ a
      ... | m , rm = tracked (λ _ → a) (λ _ → V.refl A) (F.ƛ F.rename F.S_ m)
        (λ { {n} _ → expand ⟦ A ⟧ (F.step _ F.β-ƛ (Eq.subst (F._—↠_ _) (F.cancel m n) (F.done _))) rm })
      resp (meaning O.constant) e _ _ = e
      track (meaning (O.constant {A})) {m} rm _ {n} _ = expand ⟦ A ⟧
        (F.step _ F.β-ƛ (Eq.subst (F._—↠_ _) (F.cancel m n) (F.done _))) rm

      act (meaning (O.under {C = C} {U = U} o)) f g = tracked
        (λ x → act (meaning o) (apply-map f x) (apply-map g x))
        (λ e → resp (meaning o) (congruent f e) (congruent g e))
        (emit (O.under {U = U} o) (map-tracker f) (map-tracker g))
        (λ { {m} rx → expand ⟦ C ⟧ (under-β {U = U} o (map-tracker f) (map-tracker g) m)
          (track (meaning o) (tracks f rx) (tracks g rx)) })
      resp (meaning (O.under o)) e h x = resp (meaning o) (e x) (h x)
      track (meaning (O.under {C = C} {U = U} o)) {f} {g} rf rg {m} rx = expand ⟦ C ⟧ (under-β {U = U} o f g m)
        (track (meaning o) (rf rx) (rg rx))

      act (meaning (O.quoted o)) (m , a , rm) (n , b , rn) = emit o m n , act (meaning o) a b , track (meaning o) rm rn
      resp (meaning (O.quoted o)) (e , h) (j , k) = Eq.cong₂ (emit o) e j , resp (meaning o) h k
      track (meaning (O.quoted o)) {a = m , _} {n , _} rq rr =
        F.—↠-trans (emit-cong (O.quoted o) rq rr) (quoted-β o m n)

  points : Quoting
  El (base points) = Point
  lit (base points) c = point (constant-term c) (proj₁ (constant-real c)) (proj₂ (constant-real c))
  op (base points) o (point f g rf) (point m a rm) =
    point (emit o f m) (act (meaning o) g a) (track (meaning o) rf rm)
  quot points (point m a rm) = point (BP.`quote m) (m , a , rm) (F.done _)

  private P = base points

  denote : ∀ {Δ Γ A} → Env Δ Point → Env Γ Point → Δ ؛ Γ ⊢ A → Point A
  denote = interpret points P (λ a → a)

  private
    erase : ModalSimulation points programs
    Rel (plain erase) x m = name x ≡ m
    literal (plain erase) h = refl
    operation (plain erase) o refl refl = refl
    quoted erase refl = refl

  compiled-name : ∀ {Δ Γ A} (μ : Env Δ Point) (γ : Env Γ Point) (t : Δ ؛ Γ ⊢ A) →
    name (denote μ γ t) ≡ instance-of (λ u → name (μ u)) (λ x → name (γ x)) t
  compiled-name μ γ t = fundamental erase (plain erase) (λ h → h) (λ _ → refl) (λ _ → refl) t

  soundness : ∀ {Δ Γ A} (μ : Env Δ Point) (γ : Env Γ Point) (t : Δ ؛ Γ ⊢ A) →
    Assembly.Real ⟦ A ⟧ (instance-of (λ u → name (μ u)) (λ x → name (γ x)) t) (val (denote μ γ t))
  soundness {A = A} μ γ t = Eq.subst (λ m → Assembly.Real ⟦ A ⟧ m (val (denote μ γ t))) (compiled-name μ γ t) (realizes (denote μ γ t))

  private variable A B U : Formula

  -- Runtime equality compares assembly values. In a modal environment the
  -- name must also agree. A computation supplies both steps and value equality.
  infix 4 _≈_ _≃_ _↝_
  record _≈_ {A} (a b : Point A) : Set where
    constructor equal
    field agree : Assembly._≈_ ⟦ A ⟧ (val a) (val b)
  open _≈_ public

  record _≃_ {A} (a b : Point A) : Set where
    constructor exact-name
    field same-name : name a ≡ name b
          same-value : a ≈ b
  open _≃_ public

  record _↝_ {A} (a b : Point A) : Set where
    constructor computes
    field steps : name a F.—↠ name b
          equal-value : a ≈ b
  open _↝_ public

  private
    module V (A : Formula) = Setoid (Assembly.values ⟦ A ⟧)

    reflexive : (a : Point A) → a ≈ a
    reflexive {A} a = equal (V.refl A)

    self : (a : Point A) → a ↝ a
    self a = computes (F.done _) (reflexive a)

    next : {a b c : Point A} → a ↝ b → b ↝ c → a ↝ c
    next {A} (computes r (equal e)) (computes s (equal f)) = computes (F.—↠-trans r s) (equal (V.trans A e f))

    app-eq : {f g : Point (A ⇒ B)} {x y : Point A} → f ≈ g → x ≈ y → app P f x ≈ app P g y
    app-eq {B = B} {g = g} {x} (equal e) (equal j) = equal (V.trans B (e (val x)) (Base._⟶_.congruent (val g) j))

    evaluation : Simulation P P
    Rel evaluation = _↝_
    literal evaluation h = self (lit P h)
    operation evaluation o (computes r (equal e)) (computes s (equal j)) = computes (emit-cong o r s) (equal (resp (meaning o) e j))

    exact : ModalSimulation points points
    Rel (plain exact) = _≃_
    literal (plain exact) h = exact-name refl (reflexive _)
    operation (plain exact) o (exact-name e (equal i)) (exact-name j (equal k)) = exact-name (Eq.cong₂ (emit o) e j) (equal (resp (meaning o) i k))
    quoted exact (exact-name e (equal i)) = exact-name (cong BP.`quote e) (equal (e , i))

    value-rel : Simulation P P
    Rel value-rel = _≈_
    literal value-rel h = reflexive _
    operation value-rel o (equal e) (equal h) = equal (resp (meaning o) e h)

    plug : Open P U A → Point U → Point A
    plug (const a) x = a
    plug (uses f) x = app P f x

    abstract-β : (b : Open P U A) (a : Point U) → app P (abstract₁ b) a ↝ plug b a
    abstract-β {A = A} (const b) a = computes
      (F.step _ F.β-ƛ (Eq.subst (F._—↠_ _) (F.cancel (name b) (name a)) (F.done _))) (equal (V.refl A))
    abstract-β (uses f) a = self _

    under-argument : ∀ {B C} (o : O.Op A B C) (f : Open P U A) (x : Open P U B) (a : Point U) →
      app P (op P (O.under o) (abstract₁ f) (abstract₁ x)) a ↝ op P o (plug f a) (plug x a)
    under-argument {U = U} {C = C} o f x a = next
      (computes (under-β {U = U} o (name (abstract₁ f)) (name (abstract₁ x)) (name a)) (equal (V.refl C)))
      (operation evaluation o (abstract-β f a) (abstract-β x a))

    plug-op : ∀ {B C} (o : O.Op A B C) (f : Open P U A) (x : Open P U B) (a : Point U) →
      plug (lift-op o f x) a ↝ op P o (plug f a) (plug x a)
    plug-op o (const f) (const x) a = self _
    plug-op o f@(const _) x@(uses _) a = under-argument o f x a
    plug-op o f@(uses _) x a = under-argument o f x a

    variable-β : (x : Point A) → plug fresh x ↝ x
    variable-β {A} x = computes (F.step _ F.β-ƛ (F.done _)) (equal (V.refl A))

    argument : (a : Point U) → Simulation (ordinary P U) P
    Rel (argument a) b y = plug b a ↝ y
    literal (argument a) h = self _
    operation (argument a) o {f = f} {x = x} h j = next (plug-op o f x a) (operation evaluation o h j)

  payload : Point (□ A) → Point A
  payload (point q (m , a , rm) rq) = point m a rm

  private
    same : (a : Point A) → a ≃ a
    same a = exact-name refl (reflexive a)

    forget : {a b : Point A} → a ≃ b → a ↝ b
    forget {a = a} (exact-name h e) = computes (Eq.subst (name a F.—↠_) h (F.done _)) e

    fill : Point U → Body points U A → Point A
    fill a (fixed m) = m
    fill a hole = a
    fill a (node o f x) = op P o (fill a f) (fill a x)
    fill a (boxed t) = quot points (fill a t)

    fill-op : ∀ {B C} (o : O.Op A B C) (a : Point U) (f : Body points U A) (x : Body points U B) →
      fill a (body-op o f x) ≡ op P o (fill a f) (fill a x)
    fill-op o a (fixed f) (fixed x) = refl
    fill-op o a (fixed f) hole = refl
    fill-op o a (fixed f) (node k x y) = refl
    fill-op o a (fixed f) (boxed x) = refl
    fill-op o a hole x = refl
    fill-op o a (node k f g) x = refl
    fill-op o a (boxed f) x = refl

    fill-box : (a : Point U) (t : Body points U A) → fill a (body-box t) ≡ quot points (fill a t)
    fill-box a (fixed m) = refl
    fill-box a hole = refl
    fill-box a (node o f x) = refl
    fill-box a (boxed t) = refl

    modal-argument : (a : Point U) → ModalSimulation (modal points U) points
    Rel (plain (modal-argument a)) b y = fill a b ≃ y
    literal (plain (modal-argument a)) h = same _
    operation (plain (modal-argument a)) o {f = f} {x = x} h j rewrite fill-op o a f x = operation (plain exact) o h j
    quoted (modal-argument a) {m = b} h rewrite fill-box a b = quoted exact h

    module B = Bind {R = points} {P} (λ a → a)

    read-code : (q : Point (□ U)) (b : Body points U A) → plug (B.code b) q ↝ quot points (fill (payload q) b)
    read-code q (fixed m) = self _
    read-code {U} q hole = next (variable-β q) (computes (realizes q) (equal (V.refl (□ U) {x = val q})))
    read-code {A = A} q (node o f x) = next
      (operation (argument q) (O.quoted o) {f = B.code f} {x = B.code x} (read-code q f) (read-code q x))
      (computes (quoted-β o (name (fill (payload q) f)) (name (fill (payload q) x)))
        (equal (V.refl (□ A) {x = val (quot points (fill (payload q) (node o f x)))})))
    read-code {A = A} q (boxed b) = next (apply (argument q) {f = const (lit P O.dup)} {x = B.code b} (self _) (read-code q b))
      (computes (BP.`4-`quote (name (fill (payload q) b))) (equal (V.refl (□ A) {x = val (quot points (fill (payload q) (boxed b)))})))

    read-term : (q : Point (□ U)) (b : Body points U A) → plug (B.run b) q ↝ fill (payload q) b
    read-term q (fixed m) = self _
    read-term {U} q hole = next (apply (argument q) {f = const (lit P O.eval)} {x = fresh} (self _) (read-code q hole))
      (computes (BP.`unquote-`quote (name (payload q))) (equal (V.refl U)))
    read-term q (node o f x) = operation (argument q) o {f = B.run f} {x = B.run x} (read-term q f) (read-term q x)
    read-term q (boxed b) = read-code q b

  -- Applying a source lambda, or opening any realized box, executes its
  -- body in the extended environment. For letbox the new entry is the name
  -- stored by the assembly, even when q itself is still a computation.
  apply-lam : ∀ {Δ Γ} (μ : Env Δ Point) (γ : Env Γ Point) (t : Δ ؛ Γ ,ᶜ U ⊢ A) (a : Point U) →
    app P (denote μ γ (lam t)) a ↝ denote μ (extend γ a) t
  apply-lam μ γ t a = next (abstract-β body a) (fundamental exact (argument a) {e = const} {e′ = λ x → x} forget
    {μ = μ} {ν = μ} {γ = vars} {δ = extend γ a} (λ u → same (μ u)) (λ { Z → variable-β a ; (S x) → self (γ x) }) t)
    where
      vars : Env _ (Open P _)
      vars = extend (λ x → const (γ x)) fresh
      body = interpret points (ordinary P _) const μ vars t

  open-let : ∀ {Δ Γ} (μ : Env Δ Point) (γ : Env Γ Point) (p : Δ ؛ Γ ⊢ □ U) (t : Δ ,ᶜ U ؛ Γ ⊢ A) →
    denote μ γ (letbox p t) ↝ denote (extend μ (payload (denote μ γ p))) γ t
  open-let μ γ p t = next (abstract-β body q) (fundamental (modal-argument (payload q)) (argument q)
    {e = B.run} {e′ = λ x → x} (λ { {x = b} h → next (read-term q b) (forget h) })
    {μ = names} {ν = extend μ (payload q)} {γ = λ x → const (γ x)} {δ = γ}
    (λ { Z → same (payload q) ; (S u) → same (μ u) }) (λ x → self (γ x)) t)
    where
      q = denote μ γ p
      names : Env _ (Body points _)
      names = extend (λ u → fixed (μ u)) hole
      body = interpret (modal points _) (ordinary P _) B.run names (λ x → const (γ x)) t

  private
    finish : {a b c : Point A} → a ↝ b → b ≡ c → a ↝ c
    finish h refl = h

  ordinary-β : ∀ {Δ Γ} (μ : Env Δ Point) (γ : Env Γ Point) (t : Δ ؛ Γ ,ᶜ U ⊢ A) (u : Δ ؛ Γ ⊢ U) →
    denote μ γ (lam t · u) ↝ denote μ γ (subst mvar (extend var u) t)
  ordinary-β μ γ t u = finish (apply-lam μ γ t (denote μ γ u)) (interpret-subst points P (λ a → a) (id-hom P)
    mvar (extend var u) {ν = μ} {δ = γ} (λ _ → refl) (λ { Z → refl ; (S _) → refl }) t)

  modal-β : ∀ {Δ Γ} (μ : Env Δ Point) (γ : Env Γ Point) (p : Δ ؛ ε ⊢ U) (t : Δ ,ᶜ U ؛ Γ ⊢ A) →
    denote μ γ (letbox (box p) t) ↝ denote μ γ (subst (extend mvar p) var t)
  modal-β μ γ p t = finish (open-let μ γ (box p) t) (interpret-subst points P (λ a → a) (id-hom P)
    (extend mvar p) var {ν = μ} {δ = γ} (λ { Z → refl ; (S _) → refl }) (λ _ → refl) t)

  closed-point : (t : ε ؛ ε ⊢ A) → Point A
  closed-point = denote no-points no-points

  closed-name-in : (μ γ : Env ε Point) (t : ε ؛ ε ⊢ A) → name (denote μ γ t) ≡ compile t
  closed-name-in μ γ t = fundamental erase (plain erase) (λ h → h) (λ ()) (λ ()) t

  closed-name : (t : ε ؛ ε ⊢ A) → name (closed-point t) ≡ compile t
  closed-name = closed-name-in no-points no-points

  -- Instantiating a term in the model agrees with closing it by source substitution.
  closing-denotation : ∀ {Δ Γ A} (ms : Env Δ Closed) (xs : Env Γ Closed) (t : Δ ؛ Γ ⊢ A) →
    denote (λ u → denote no-points (λ ()) (ms u)) (λ x → closed-point (xs x)) t ≡ closed-point (subst ms xs t)
  closing-denotation ms xs t = interpret-subst points P (λ a → a) (id-hom P) ms xs {ν = no-points} {δ = no-points}
    (λ _ → refl) (λ _ → refl) t

  compile-β-lam : ∀ {U A} (t : ε ؛ ε ,ᶜ U ⊢ A) (u : ε ؛ ε ⊢ U) →
    compile (lam t · u) F.—↠ compile (subst mvar (extend var u) t)
  compile-β-lam t u = Eq.subst₂ F._—↠_ (closed-name (lam t · u)) (closed-name (subst mvar (extend var u) t))
    (steps (ordinary-β no-points no-points t u))

  compile-β-box : ∀ {U A} (p : ε ؛ ε ⊢ U) (t : ε ,ᶜ U ؛ ε ⊢ A) →
    compile (letbox (box p) t) F.—↠ compile (subst (extend mvar p) var t)
  compile-β-box p t = Eq.subst₂ F._—↠_ (closed-name (letbox (box p) t)) (closed-name (subst (extend mvar p) var t))
    (steps (modal-β no-points no-points p t))

  private
    chain : {a b c : Point A} → a ≈ b → b ≈ c → a ≈ c
    chain {A} (equal e) (equal f) = equal (V.trans A e f)

    back : {a b : Point A} → a ≈ b → b ≈ a
    back {A} (equal e) = equal (V.sym A e)

    payload-eq : {q r : Point (□ A)} → q ≈ r → payload q ≃ payload r
    payload-eq (equal (e , h)) = exact-name e (equal h)

    representative : (v : Assembly.El ⟦ A ⟧) → Point A
    representative {A} v = point (proj₁ rep) v (proj₂ rep)
      where rep = Assembly.cover ⟦ A ⟧ v

  -- Every run-time source step preserves assembly equality. The modal β
  -- case above also supplies an actual System F reduction at every result type.
  reduction-sound : ∀ {Δ Γ A} (μ : Env Δ Point) (γ : Env Γ Point) {t u : Δ ؛ Γ ⊢ A} →
    t —→ u → denote μ γ t ≈ denote μ γ u
  reduction-sound μ γ (β-lam {t = t} {u}) = equal-value (ordinary-β μ γ t u)
  reduction-sound μ γ (β-box {p = p} {t}) = equal-value (modal-β μ γ p t)
  reduction-sound μ γ (β-fst {A = A}) = equal (V.refl A)
  reduction-sound μ γ (β-snd {B = B}) = equal (V.refl B)
  reduction-sound μ γ (ξ-lam {t = t} {u} r) = equal (λ v → agree (chain (equal-value (apply-lam μ γ t (representative v)))
    (chain (reduction-sound μ (extend γ (representative v)) r) (back (equal-value (apply-lam μ γ u (representative v)))))))
  reduction-sound μ γ (ξ-app₁ r) = app-eq (reduction-sound μ γ r) (reflexive _)
  reduction-sound μ γ (ξ-app₂ {f = f} r) = app-eq (reflexive (denote μ γ f)) (reduction-sound μ γ r)
  reduction-sound μ γ (ξ-pair₁ {z = z} r) = app-eq (app-eq (reflexive (lit P O.pair)) (reduction-sound μ γ r)) (reflexive (denote μ γ z))
  reduction-sound μ γ (ξ-pair₂ {z = z} r) = app-eq (reflexive (app P (lit P O.pair) (denote μ γ z))) (reduction-sound μ γ r)
  reduction-sound μ γ (ξ-fst r) = app-eq (reflexive (lit P O.fst)) (reduction-sound μ γ r)
  reduction-sound μ γ (ξ-snd r) = app-eq (reflexive (lit P O.snd)) (reduction-sound μ γ r)
  reduction-sound μ γ (ξ-let₁ {p = p} {q} {t} r) = chain (equal-value (open-let μ γ p t)) (chain
    (fundamental exact value-rel same-value (λ { Z → payload-eq (reduction-sound μ γ r) ; (S u) → same (μ u) })
      (λ x → reflexive (γ x)) t) (back (equal-value (open-let μ γ q t))))
  reduction-sound μ γ (ξ-let₂ {p = p} {t} {u} r) = chain (equal-value (open-let μ γ p t)) (chain
    (reduction-sound (extend μ (payload (denote μ γ p))) γ r) (back (equal-value (open-let μ γ p u))))

  -- Applying the curried tracker to the two environments.
  private
    supply-rel : ∀ {D E} (d : Simulation D E) (F : Formula → Formula) Γ {f g} →
      Rel d {arrows F Γ A} f g → ∀ {γ : Env Γ (λ X → El D (F X))} {δ : Env Γ (λ X → El E (F X))} → (∀ {B} (x : Γ ∋ B) → Rel d {F B} (γ x) (δ x)) →
      Rel d (supply D F Γ f γ) (supply E F Γ g δ)
    supply-rel d F ε h env = h
    supply-rel d F (Γ ,ᶜ A) h env = apply d (supply-rel d F Γ h (λ x → env (S x))) (env Z)

    ordinary-arguments : ∀ {Δ A} Γ (t : Δ ؛ Γ ⊢ A) (μ : Env Δ Point) (γ : Env Γ Point) →
      supply P (λ X → X) Γ (denote μ no-points (ordinary-lambdas Γ t)) γ ↝ denote μ γ t
    ordinary-arguments ε t μ γ = fundamental exact evaluation forget (λ u → same (μ u)) (λ ()) t
    ordinary-arguments (Γ ,ᶜ A) t μ γ = next
      (apply evaluation (ordinary-arguments Γ (lam t) μ (λ x → γ (S x))) (self (γ Z)))
      (next (apply-lam μ (λ x → γ (S x)) t (γ Z)) (fundamental exact evaluation forget (λ u → same (μ u))
        (λ { Z → self (γ Z) ; (S x) → self (γ (S x)) }) t))

    bind-input-β : ∀ {Δ Γ U A} (t : Δ ,ᶜ U ؛ Γ ⊢ A) (qs : Env (Δ ,ᶜ U) (λ B → Point (□ B))) (γ : Env Γ Point) →
      denote (λ u → payload (qs (S u))) (extend γ (qs Z)) (bind-input t) ↝ denote (λ u → payload (qs u)) γ t
    bind-input-β t qs γ = finish (open-let _ (extend γ (qs Z)) (var Z) (rename (λ u → u) S_ t))
      (sym (interpret-rename points P (λ x → x) (λ u → u) S_ (λ { Z → refl ; (S _) → refl }) (λ _ → refl) t))

    modal-arguments : ∀ {A} Δ (t : Δ ؛ ε ⊢ A) (qs : Env Δ (λ X → Point (□ X))) →
      supply P □_ Δ (denote no-points no-points (modal-lambdas Δ t)) qs ↝ denote (λ u → payload (qs u)) no-points t
    modal-arguments ε t qs = fundamental exact evaluation forget (λ ()) (λ ()) t
    modal-arguments (Δ ,ᶜ A) t qs = next
      (apply evaluation (modal-arguments Δ (lam (bind-input t)) (λ x → qs (S x))) (self (qs Z)))
      (next (apply-lam (λ u → payload (qs (S u))) no-points (bind-input t) (qs Z)) (bind-input-β t qs no-points))

  -- The same closed program tracks this judgment for all realizers in both
  -- contexts. Its modal inputs can compute before yielding their quotations.
  tracks-context : ∀ {Δ Γ A} (t : Δ ؛ Γ ⊢ A) (qs : Env Δ (λ X → Point (□ X))) (γ : Env Γ Point) →
    Assembly.Real ⟦ A ⟧ (run-tracker t (λ u → name (qs u)) (λ x → name (γ x)))
      (val (denote (λ u → payload (qs u)) γ t))
  tracks-context {Δ} {Γ} {A} t qs γ = Assembly.expand ⟦ A ⟧ (Eq.subst (F._—↠ name result) erased (steps execution)) (realizes result)
    where
      result = denote (λ u → payload (qs u)) γ t
      closed-term = modal-lambdas Δ (ordinary-lambdas Γ t)
      supplied = supply P (λ X → X) Γ (supply P □_ Δ (denote no-points no-points closed-term) qs) γ
      erased : name supplied ≡ run-tracker t (λ u → name (qs u)) (λ x → name (γ x))
      erased = supply-rel (plain erase) (λ X → X) Γ
        (supply-rel (plain erase) □_ Δ (closed-name closed-term) (λ u → refl)) (λ x → refl)
      execution : supplied ↝ result
      execution = next (supply-rel evaluation (λ X → X) Γ (modal-arguments Δ (ordinary-lambdas Γ t) qs) (λ x → self (γ x)))
        (ordinary-arguments Γ t (λ u → payload (qs u)) γ)

  -- Ordinary variables are extensional. Modal variables carry both their
  -- assembly value and the literal name available at each quotation.
  env-congruent : ∀ {Δ Γ A} {μ ν : Env Δ Point} {γ δ : Env Γ Point} →
    (∀ {B} (u : Δ ∋ B) → μ u ≃ ν u) → (∀ {B} (x : Γ ∋ B) → γ x ≈ δ x) →
    (t : Δ ؛ Γ ⊢ A) → denote μ γ t ≈ denote ν δ t
  env-congruent = fundamental exact value-rel same-value

  -- Closing the free variables of the open System F term.
  private
    closing : ∀ {Ξ} (σ : F.Subst F.∅ Ξ F.∅) → Simulation P (scoped Ξ)
    Rel (closing σ) a t = F.subst σ t ≡ name a
    literal (closing σ) c = closed-sub σ (constant-term c)
    operation (closing σ) o {g = t} {y = u} h j = trans (emit-subst σ o t u) (Eq.cong₂ (emit o) h j)

    with-inputs-steps : ∀ {Ξ Γ A} (σ : F.Subst F.∅ Ξ F.∅) Δ (t : Δ ؛ Γ ⊢ A)
      (ms : Env Δ (λ B → Scoped Ξ (□ B))) (xs : Env Γ (Scoped Ξ))
      (qs : Env Δ (λ B → Point (□ B))) (γ : Env Γ Point) →
      (∀ {B} (u : Δ ∋ B) → F.subst σ (ms u) ≡ name (qs u)) →
      (∀ {B} (x : Γ ∋ B) → F.subst σ (xs x) ≡ name (γ x)) →
      F.subst σ (with-inputs Δ t ms xs) F.—↠ name (denote (λ u → payload (qs u)) γ t)
    with-inputs-steps σ ε t ms xs qs γ m v = Eq.subst (F._—↠_ _) computed (F.done _)
      where
        computed : F.subst σ (with-inputs ε t ms xs) ≡ name (denote (λ u → payload (qs u)) γ t)
        computed = fundamental erase (closing σ) (λ { {y = c} h → trans (closed-sub σ c) (sym h) }) (λ ()) v t
    with-inputs-steps σ (Δ ,ᶜ U) t ms xs qs γ m v =
      F.—↠-trans (with-inputs-steps σ Δ (bind-input t) (λ u → ms (S u)) (extend xs (ms Z))
        (λ u → qs (S u)) (extend γ (qs Z)) (λ u → m (S u)) (λ { Z → m Z ; (S x) → v x }))
        (steps (bind-input-β t qs γ))

  close-open : ∀ {Δ Γ A} (t : Δ ؛ Γ ⊢ A) (σ : F.Subst F.∅ (target-context Δ Γ) F.∅)
    (qs : Env Δ (λ B → Point (□ B))) (γ : Env Γ Point) →
    (∀ {B} (u : Δ ∋ B) → σ (modal-var Δ Γ u) ≡ name (qs u)) →
    (∀ {B} (x : Γ ∋ B) → σ (ordinary-var Δ Γ x) ≡ name (γ x)) →
    F.subst σ (compile-open t) F.—↠ name (denote (λ u → payload (qs u)) γ t)
  close-open {Δ} {ε} t σ qs γ m v = with-inputs-steps σ Δ t (λ u → F.` modal-var Δ ε u) (λ ()) qs γ m (λ ())
  close-open {Δ} {Γ ,ᶜ A} t σ = with-inputs-steps σ Δ t (λ u → F.` modal-var Δ (Γ ,ᶜ A) u)
    (λ x → F.` ordinary-var Δ (Γ ,ᶜ A) x)

  -- A closing target substitution assigns arbitrary box realizers to Δ and
  -- ordinary realizers to Γ. Applying it to the open compiler output realizes A.
  open-soundness : ∀ {Δ Γ A} (t : Δ ؛ Γ ⊢ A) (σ : F.Subst F.∅ (target-context Δ Γ) F.∅)
    (qs : Env Δ (λ B → Assembly.El ⟦ □ B ⟧)) (xs : Env Γ (λ B → Assembly.El ⟦ B ⟧)) →
    (∀ {B} (u : Δ ∋ B) → Assembly.Real ⟦ □ B ⟧ (σ (modal-var Δ Γ u)) (qs u)) →
    (∀ {B} (x : Γ ∋ B) → Assembly.Real ⟦ B ⟧ (σ (ordinary-var Δ Γ x)) (xs x)) →
    F.subst σ (compile-open t) ⊩ ⟦ A ⟧
  open-soundness {Δ} {Γ} {A} t σ qs xs qm xv = val result , Assembly.expand ⟦ A ⟧ computation (realizes result)
    where
      boxes : Env Δ (λ B → Point (□ B))
      boxes u = point (σ (modal-var Δ Γ u)) (qs u) (qm u)
      vars : Env Γ Point
      vars x = point (σ (ordinary-var Δ Γ x)) (xs x) (xv x)
      result = denote (λ u → payload (boxes u)) vars t
      computation = close-open t σ boxes vars (λ _ → refl) (λ _ → refl)

module Computation (types : Types) where
  open Target types

  -- The closed reduction laws need no hypothesis about the atoms. Soundness
  -- gives the same System F reductions at every valuation, including this one.
  private
    module M = Model types (λ _ → Base.empty-assembly)
  open M public using (compile-β-lam; compile-β-box)
  open Target types public using (compile-open-closed)
