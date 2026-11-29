module Bimodal.Hilbert.ContextualEquivalence where

open import Bimodal.Hilbert
open import Bimodal.Hilbert.Confluence using (church-rosser)
open import Bimodal.Hilbert.Properties using (box-canonicity; unique-box-payload; normalize; nf; nf-unit)
open import Data.Product using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _×ₚ_)
import Data.Unit.Base as U
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private variable
  A B D : Ty

data Scope : Set where runtime full : Scope

private variable i : Scope

-- A runtime hole can occur on either side of application. The closed
-- surrounding terms may contain every operation of the language.
data Context : Scope → Ty → Ty → Set where
  hole : Context i A A
  left : Context i A (B ⇒ D) → ⊢ B → Context i A D
  right : ⊢ B ⇒ D → Context i A B → Context i A D
  under-nec : ∀ q → Context full A B → Context full A (Box q B)
  under-fix : Context full A (□ B ⇒ B) → Context full A B

plug : ∀ {i} → Context i A B → ⊢ A → ⊢ B
plug hole t = t
plug (left c x) t = plug c t · x
plug (right f c) t = f · plug c t
plug (under-nec q c) t = nec q (plug c t)
plug (under-fix c) t = fix (plug c t)

-- The external observation reads the literal unit proof in returned explicit
-- code. For instance, nec E unit and nec E (k · unit · unit) are distinguishable.
SamePayload : ∀ {q A} → ⊢ Box q A → ⊢ Box q A → Set
SamePayload {q} t u = Σ _ λ w → (t —↠ nec q w) ×ₚ (u —↠ nec q w)

ContextuallyEqual : Scope → ⊢ A → ⊢ A → Set
ContextuallyEqual {A} i t u = (c : Context i A (⊠ ⊤)) → SamePayload (plug c t) (plug c u)

unit-result : (t : ⊢ ⊤) → t —↠ unit
unit-result t with normalize t
... | nf path nf-unit = path

-- Putting the hole inside literal code exposes even an erased argument.
full-equality : ∀ {t u : ⊢ A} → ContextuallyEqual full t u → t ≡ u
full-equality {t = t} {u} eq with eq (under-nec E (right (k · unit) hole))
... | w , l , r with unique-box-payload done l | unique-box-payload done r
...   | refl | refl = refl

identical-in-context : ∀ {i} {t u : ⊢ A} → t ≡ u → ContextuallyEqual i t u
identical-in-context refl c with box-canonicity (plug c _)
... | w , r = w , r , r

contextual-sym : ∀ {t u : ⊢ A} → ContextuallyEqual i t u → ContextuallyEqual i u t
contextual-sym e c with e c
... | w , l , r = w , r , l

contextual-trans : ∀ {t u v : ⊢ A} → ContextuallyEqual i t u → ContextuallyEqual i u v → ContextuallyEqual i t v
contextual-trans e d c with e c | d c
... | w , l , m | w′ , n , r with unique-box-payload m n
...   | refl = w , l , r

private
  nest : Context i B D → Context i A B → Context i A D
  nest hole c = c
  nest (left d x) c = left (nest d c) x
  nest (right f d) c = right f (nest d c)
  nest (under-nec q d) c = under-nec q (nest d c)
  nest (under-fix d) c = under-fix (nest d c)

  plug-nest : (d : Context i B D) (c : Context i A B) (x : ⊢ A) →
    plug d (plug c x) ≡ plug (nest d c) x
  plug-nest hole c x = refl
  plug-nest (left d y) c x rewrite plug-nest d c x = refl
  plug-nest (right f d) c x rewrite plug-nest d c x = refl
  plug-nest (under-nec q d) c x rewrite plug-nest d c x = refl
  plug-nest (under-fix d) c x rewrite plug-nest d c x = refl

contextual-cong : (c : Context i A B) {t u : ⊢ A} →
  ContextuallyEqual i t u → ContextuallyEqual i (plug c t) (plug c u)
contextual-cong c {t} {u} e d rewrite plug-nest d c t | plug-nest d c u = e (nest d c)

private
  plug-steps : (c : Context runtime A B) {t u : ⊢ A} → t —↠ u → plug c t —↠ plug c u
  plug-steps hole r = r
  plug-steps (left c x) r = app₁* (plug-steps c r)
  plug-steps (right f c) r = app₂* (plug-steps c r)

conversion-runtime : ∀ {t u : ⊢ A} → t ≈ u → ContextuallyEqual runtime t u
conversion-runtime e c with church-rosser e
... | v , l , r with box-canonicity (plug c v)
...   | w , path = w , trans* (plug-steps c l) path , trans* (plug-steps c r) path

-- Functions must take related arguments to related results. Explicit code
-- can be evaluated, so its common payload must also be related to itself.
Rel : (A : Ty) → ⊢ A → ⊢ A → Set
Rel (A ⇒ B) f g = ∀ {x y} → Rel A x y → Rel B (f · x) (g · y)
Rel (A × B) p r = Rel A (fst · p) (fst · r) ×ₚ Rel B (snd · p) (snd · r)
Rel (Box E A) p r = Σ _ λ w → (p —↠ nec E w) ×ₚ (r —↠ nec E w) ×ₚ Rel A w w
Rel (Box I A) p r = SamePayload p r
Rel ⊤ _ _ = U.⊤
Rel (atom _) _ _ = U.⊤

private
  expand : ∀ A {t t′ u u′} → t —↠ t′ → u —↠ u′ → Rel A t′ u′ → Rel A t u
  expand (A ⇒ B) l r f x = expand B (app₁* l) (app₁* r) (f x)
  expand (A × B) l r (x , y) = expand A (app₂* l) (app₂* r) x , expand B (app₂* l) (app₂* r) y
  expand (Box E A) l r (w , a , b , x) = w , trans* l a , trans* r b , x
  expand (Box I A) l r (w , a , b) = w , trans* l a , trans* r b
  expand ⊤ _ _ _ = U.tt
  expand (atom _) _ _ _ = U.tt

  quoted-K : ∀ {A B q} {f : ⊢ A ⇒ B} {x} {p r} → p —↠ nec q f → r —↠ nec q x →
    K q · p · r —↠ nec q (f · x)
  quoted-K l r = trans* (app₁* (app₂* l)) (trans* (app₂* r) (step β-K done))

  fundamental : (t : ⊢ A) → Rel A t t
  fundamental (k {A}) x _ = expand A (step β-k done) (step β-k done) x
  fundamental (s {C = C}) f g x = expand C (step β-s done) (step β-s done) (f x (g x))
  fundamental unit = U.tt
  fundamental (pair {A} {B}) x y =
    expand A (step β-fst done) (step β-fst done) x , expand B (step β-snd done) (step β-snd done) y
  fundamental fst = proj₁
  fundamental snd = proj₂
  fundamental (K E) (f , l , r , a) (x , l′ , r′ , b) =
    f · x , quoted-K l l′ , quoted-K r r′ , a b
  fundamental (K I) (f , l , r) (x , l′ , r′) = f · x , quoted-K l l′ , quoted-K r r′
  fundamental (eval {A}) (_ , l , r , a) =
    expand A (trans* (app₂* l) (step β-eval done)) (trans* (app₂* r) (step β-eval done)) a
  fundamental four-E (x , l , r , a) = nec E x , trans* (app₂* l) (step β-four-E done) ,
    trans* (app₂* r) (step β-four-E done) , x , done , done , a
  fundamental löb (f , l , r) = fix f , trans* (app₂* l) (step β-löb done) , trans* (app₂* r) (step β-löb done)
  fundamental forget (x , l , r , _) = x , trans* (app₂* l) (step β-forget done) , trans* (app₂* r) (step β-forget done)
  fundamental box-code (x , l , r) = nec I x , trans* (app₂* l) (step β-box-code done) ,
    trans* (app₂* r) (step β-box-code done) , x , done , done
  fundamental code-box (x , l , r) = nec E x , trans* (app₂* l) (step β-code-box done) ,
    trans* (app₂* r) (step β-code-box done)
  fundamental (f · x) = fundamental f (fundamental x)
  fundamental (nec E x) = x , done , done , fundamental x
  fundamental (nec I x) = x , done , done
  fundamental {A} (fix f) = expand A (step β-fix done) (step β-fix done) (fundamental f (fix f , done , done))

  compatible : (c : Context runtime A B) {t u : ⊢ A} → Rel A t u → Rel B (plug c t) (plug c u)
  compatible hole h = h
  compatible (left c x) h = compatible c h (fundamental x)
  compatible (right f c) h = fundamental f (compatible c h)

contextual : ∀ {t u : ⊢ A} → Rel A t u → ContextuallyEqual runtime t u
contextual h c with compatible c h
... | w , l , r , _ = w , l , r
