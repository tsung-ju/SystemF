module Bimodal.Hilbert.StrongNormalization where

open import Bimodal.Hilbert
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (proj₁; proj₂; _,_) renaming (_×_ to _×ₚ_)
import Data.Unit.Base as U

private variable A B C : Ty

data StronglyNormalizing (t : ⊢ A) : Set where
  sn : (∀ {u} → t —→ u → StronglyNormalizing u) → StronglyNormalizing t

private
  -- The observations at products and explicit boxes apply to every reachable
  -- introduction. An implicit name has no elimination that runs its payload.
  mutual
    Red : (A : Ty) → ⊢ A → Set
    Red A t = StronglyNormalizing t ×ₚ Observe A t

    Observe : (A : Ty) → ⊢ A → Set
    Observe (A ⇒ B) f = ∀ {x} → Red A x → Red B (f · x)
    Observe (A × B) t = ∀ {x y} → t —↠ pair · x · y → Red A x ×ₚ Red B y
    Observe (Box E A) t = ∀ {x} → t —↠ nec E x → Red A x
    Observe (Box I A) t = U.⊤
    Observe ⊤ t = U.⊤
    Observe (atom _) t = U.⊤

  reduct : ∀ A {t u} → Red A t → t —→ u → Red A u
  reduct A (sn next , obs) h = next h , descend A obs h
    where
      descend : ∀ A {t u} → Observe A t → t —→ u → Observe A u
      descend (A ⇒ B) f h x = reduct B (f x) (ξ-app₁ h)
      descend (A × B) p h r = p (step h r)
      descend (Box E A) p h r = p (step h r)
      descend (Box I A) _ _ = U.tt
      descend ⊤ _ _ = U.tt
      descend (atom _) _ _ = U.tt

  -- A saturated eliminator cannot introduce a pair or a box. Applying it to
  -- another argument can only step in the function or the argument.
  data Elimination : ∀ {A} → ⊢ A → Set where
    ek : ∀ {x : ⊢ A} {y : ⊢ B} → Elimination (k · x · y)
    es : ∀ {f : ⊢ A ⇒ B ⇒ C} {g x} → Elimination (s · f · g · x)
    efst : ∀ {p : ⊢ A × B} → Elimination (fst · p)
    esnd : ∀ {p : ⊢ A × B} → Elimination (snd · p)
    eK : ∀ {q} {f : ⊢ Box q (A ⇒ B)} {x} → Elimination (K q · f · x)
    eeval : ∀ {p : ⊢ ⊠ A} → Elimination (eval · p)
    efour : ∀ {p : ⊢ ⊠ A} → Elimination (four-E · p)
    elöb : ∀ {p : ⊢ □ (□ A ⇒ A)} → Elimination (löb · p)
    eforget : ∀ {p : ⊢ ⊠ A} → Elimination (forget · p)
    ebox : ∀ {p : ⊢ □ A} → Elimination (box-code · p)
    ecode : ∀ {p : ⊢ □ A} → Elimination (code-box · p)
    efix : ∀ {f : ⊢ □ A ⇒ A} → Elimination (fix f)
    eapp : ∀ {f : ⊢ A ⇒ B} {x} → Elimination f → Elimination (f · x)

  application-step : ∀ {f : ⊢ A ⇒ B} {x} → Elimination f
    → (∀ {g} → f —→ g → Red B (g · x)) → (∀ {y} → x —→ y → Red B (f · y))
    → ∀ {u} → f · x —→ u → Red B u
  application-step _ l r (ξ-app₁ h) = l h
  application-step _ l r (ξ-app₂ h) = r h
  application-step (eapp ()) _ _ β-k
  application-step (eapp (eapp ())) _ _ β-s
  application-step () _ _ β-fst
  application-step () _ _ β-snd
  application-step (eapp ()) _ _ β-K
  application-step () _ _ β-eval
  application-step () _ _ β-four-E
  application-step () _ _ β-löb
  application-step () _ _ β-forget
  application-step () _ _ β-box-code
  application-step () _ _ β-code-box

  -- Tait's expansion property. Every possible immediate reduct is computable.
  expand : ∀ A {t} → Elimination t → (∀ {u} → t —→ u → Red A u) → Red A t
  expand A e next = sn (λ h → proj₁ (next h)) , observe A e next
    where
      observe : ∀ A {t} → Elimination t → (∀ {u} → t —→ u → Red A u) → Observe A t
      observe (A ⇒ B) {t} e next x = apply-accessible (proj₁ x) x
        where
          apply-accessible : ∀ {x} → StronglyNormalizing x → Red A x → Red B (t · x)
          apply-accessible (sn smaller) x = expand B (eapp e) (application-step e
            (λ h → proj₂ (next h) x) (λ h → apply-accessible (smaller h) (reduct A x h)))
      observe (A × B) (eapp (eapp ())) _ done
      observe (A × B) e next (step h r) = proj₂ (next h) r
      observe (Box E A) () _ done
      observe (Box E A) e next (step h r) = proj₂ (next h) r
      observe (Box I A) _ _ = U.tt
      observe ⊤ _ _ = U.tt
      observe (atom _) _ _ = U.tt

  -- Induct on all reductions of the arguments, including an argument that
  -- the head step may erase or duplicate.
  arguments₁ : ∀ {A} {P : ⊢ A → Set}
    → (∀ {x} → Red A x → (∀ {u} → x —→ u → P u) → P x)
    → ∀ {x} → Red A x → P x
  arguments₁ {A} {P} body x = go (proj₁ x) x
    where
      go : ∀ {x} → StronglyNormalizing x → Red A x → P x
      go (sn smaller) x = body x (λ h → go (smaller h) (reduct A x h))

  arguments₂ : ∀ {A B} {P : ⊢ A → ⊢ B → Set}
    → (∀ {x y} → Red A x → Red B y
      → (∀ {u} → x —→ u → P u y) → (∀ {v} → y —→ v → P x v) → P x y)
    → ∀ {x y} → Red A x → Red B y → P x y
  arguments₂ {A} {B} {P} body rx ry = arguments₁ {P = λ x → ∀ {y} → Red B y → P x y}
    (λ x left → arguments₁ (λ y right → body x y (λ h → left h y) right)) rx ry

  arguments₃ : ∀ {A B C} {P : ⊢ A → ⊢ B → ⊢ C → Set}
    → (∀ {f g x} → Red A f → Red B g → Red C x
      → (∀ {u} → f —→ u → P u g x) → (∀ {v} → g —→ v → P f v x)
      → (∀ {y} → x —→ y → P f g y) → P f g x)
    → ∀ {f g x} → Red A f → Red B g → Red C x → P f g x
  arguments₃ {A} {B} {C} {P} body rf rg rx = arguments₂ {P = λ f g → ∀ {x} → Red C x → P f g x}
    (λ f g left middle → arguments₁ (λ x right → body f g x (λ h → left h x) (λ h → middle h x) right)) rf rg rx

  quote-E : ∀ {x} → Red A x → Red (⊠ A) (nec E x)
  quote-E x = sn (λ ()) , λ { done → x ; (step () _) }

  quote-I : (x : ⊢ A) → Red (□ A) (nec I x)
  quote-I x = sn (λ ()) , U.tt

  k-full : ∀ {x : ⊢ A} {y : ⊢ B} → Red A x → Red B y → Red A (k · x · y)
  k-full {A} = arguments₂ {P = λ x y → Red A (k · x · y)} λ x y left right → expand A ek λ where
    β-k → x
    (ξ-app₁ (ξ-app₁ ()))
    (ξ-app₁ (ξ-app₂ h)) → left h
    (ξ-app₂ h) → right h

  s-full : ∀ {f : ⊢ A ⇒ B ⇒ C} {g x}
    → Red (A ⇒ B ⇒ C) f → Red (A ⇒ B) g → Red A x → Red C (s · f · g · x)
  s-full {C = C} = arguments₃ {P = λ f g x → Red C (s · f · g · x)} λ f g x left middle right →
    expand C es λ where
      β-s → proj₂ (proj₂ f x) (proj₂ g x)
      (ξ-app₁ (ξ-app₁ (ξ-app₁ ())))
      (ξ-app₁ (ξ-app₁ (ξ-app₂ h))) → left h
      (ξ-app₁ (ξ-app₂ h)) → middle h
      (ξ-app₂ h) → right h

  pair-full : ∀ {x : ⊢ A} {y : ⊢ B} → Red A x → Red B y → Red (A × B) (pair · x · y)
  pair-full {A} {B} = arguments₂ {P = λ x y → Red (A × B) (pair · x · y)} build
    where
      build : ∀ {x y} → Red A x → Red B y
        → (∀ {u} → x —→ u → Red (A × B) (pair · u · y))
        → (∀ {v} → y —→ v → Red (A × B) (pair · x · v)) → Red (A × B) (pair · x · y)
      build {x} {y} rx ry left right = sn (λ h → proj₁ (next h)) , components
        where
          next : ∀ {u} → pair · x · y —→ u → Red (A × B) u
          next (ξ-app₁ (ξ-app₁ ()))
          next (ξ-app₁ (ξ-app₂ h)) = left h
          next (ξ-app₂ h) = right h

          components : Observe (A × B) (pair · x · y)
          components done = rx , ry
          components (step h r) = proj₂ (next h) r

  K-full : ∀ q {f : ⊢ Box q (A ⇒ B)} {x}
    → Red (Box q (A ⇒ B)) f → Red (Box q A) x → Red (Box q B) (K q · f · x)
  K-full {A} {B} q = arguments₂ {P = λ f x → Red (Box q B) (K q · f · x)} λ f x left right →
    expand (Box q B) eK (next q f x left right)
    where
      next : ∀ q {f : ⊢ Box q (A ⇒ B)} {x} → Red (Box q (A ⇒ B)) f → Red (Box q A) x
        → (∀ {g} → f —→ g → Red (Box q B) (K q · g · x))
        → (∀ {y} → x —→ y → Red (Box q B) (K q · f · y))
        → ∀ {u} → K q · f · x —→ u → Red (Box q B) u
      next E f x l r β-K = quote-E (proj₂ (proj₂ f done) (proj₂ x done))
      next I f x l r β-K = quote-I _
      next q f x l r (ξ-app₁ (ξ-app₁ ()))
      next q f x l r (ξ-app₁ (ξ-app₂ h)) = l h
      next q f x l r (ξ-app₂ h) = r h

  eliminate₁ : (f : ⊢ A ⇒ B) → (∀ {x} → Elimination (f · x))
    → (∀ {x} → Red A x → (∀ {y} → x —→ y → Red B (f · y)) → ∀ {u} → f · x —→ u → Red B u)
    → ∀ {x} → Red A x → Red B (f · x)
  eliminate₁ {B = B} f e cases = arguments₁ {P = λ x → Red B (f · x)}
    (λ x smaller → expand B e (cases x smaller))

  fundamental : (t : ⊢ A) → Red A t
  fundamental (k {A} {B}) = sn (λ ()) , λ x → prefix x , k-full x
    where
      prefix = arguments₁ {P = λ x → StronglyNormalizing (k {A} {B} · x)} λ _ smaller →
        sn λ { (ξ-app₁ ()) ; (ξ-app₂ h) → smaller h }
  fundamental (s {A} {B} {C}) = sn (λ ()) , λ f → prefix₁ f , λ g → prefix₂ f g , s-full f g
    where
      prefix₁ = arguments₁ {P = λ f → StronglyNormalizing (s {A} {B} {C} · f)} λ _ smaller →
        sn λ { (ξ-app₁ ()) ; (ξ-app₂ h) → smaller h }
      prefix₂ = arguments₂ {P = λ f g → StronglyNormalizing (s {A} {B} {C} · f · g)} λ _ _ l r →
        sn λ { (ξ-app₁ (ξ-app₁ ())) ; (ξ-app₁ (ξ-app₂ h)) → l h ; (ξ-app₂ h) → r h }
  fundamental unit = sn (λ ()) , U.tt
  fundamental (pair {A} {B}) = sn (λ ()) , λ x → prefix x , pair-full x
    where
      prefix = arguments₁ {P = λ x → StronglyNormalizing (pair {A} {B} · x)} λ _ smaller →
        sn λ { (ξ-app₁ ()) ; (ξ-app₂ h) → smaller h }
  fundamental fst = sn (λ ()) , eliminate₁ fst efst λ where
    p _ β-fst → proj₁ (proj₂ p done)
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental snd = sn (λ ()) , eliminate₁ snd esnd λ where
    p _ β-snd → proj₂ (proj₂ p done)
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental (K {A} {B} q) = sn (λ ()) , λ f → prefix f , K-full q f
    where
      prefix = arguments₁ {P = λ f → StronglyNormalizing (K {A} {B} q · f)} λ _ smaller →
        sn λ { (ξ-app₁ ()) ; (ξ-app₂ h) → smaller h }
  fundamental eval = sn (λ ()) , eliminate₁ eval eeval λ where
    p _ β-eval → proj₂ p done
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental four-E = sn (λ ()) , eliminate₁ four-E efour λ where
    p _ β-four-E → quote-E p
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental löb = sn (λ ()) , eliminate₁ löb elöb λ where
    _ _ β-löb → quote-I _
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental forget = sn (λ ()) , eliminate₁ forget eforget λ where
    _ _ β-forget → quote-I _
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental box-code = sn (λ ()) , eliminate₁ box-code ebox λ where
    p _ β-box-code → quote-E p
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental code-box = sn (λ ()) , eliminate₁ code-box ecode λ where
    _ _ β-code-box → quote-I _
    _ _ (ξ-app₁ ())
    _ smaller (ξ-app₂ h) → smaller h
  fundamental (f · x) = proj₂ (fundamental f) (fundamental x)
  fundamental (nec E x) = quote-E (fundamental x)
  fundamental (nec I x) = quote-I x
  -- The recursive occurrence is the payload of an implicit name.
  fundamental {A} (fix f) = expand A efix λ where
    β-fix → proj₂ (fundamental f) (quote-I (fix f))

strong-normalization : (t : ⊢ A) → StronglyNormalizing t
strong-normalization t = proj₁ (fundamental t)
