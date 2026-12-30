module

public import TensorOS.WordMixtures
public import TensorOS.ParityAction

@[expose] public section

/-!
# An arbitrary family of real finite-dimensional representations in tensor coordinates
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

structure Family (I : Type) where
  dim : I → ℕ
  action : ∀ s, Action (dim s)

namespace Family
variable {I : Type} (A : Family I)

abbrev Label := Σ s, Fin (A.dim s)

structure Seed where
  sector : I
  column : Fin (A.dim sector)
  degree : ℕ
  right : Tuple degree

abbrev rank (s : A.Seed) := s.degree

abbrev slot (i : Index A.rank) := Fin (A.dim i.1.sector)

def basis (i : Index A.rank) (l : A.slot i) : A.Label := ⟨i.1.sector,l⟩

def entry (i : Index A.rank) (l : A.slot i) : ℂ :=
  ((A.action i.1.sector).weights i.1.column i.1.right i.2 l : ℂ)

abbrev Terms (i : Fin n → Index A.rank) := Choices A.slot i

def word (i : Fin n → Index A.rank) (u : A.Terms i) : Fin n → A.Label :=
  branch A.slot i A.basis u

def coeff (i : Fin n → Index A.rank) (u : A.Terms i) :=
  amplitude A.slot i A.entry u

def sign (t : A.Label) := (A.action t.1).sign t.2

def parityOf (t : Fin n → A.Label) := ∏ k, A.sign (t k)

lemma coeff_real (i : Fin n → Index A.rank) (u : A.Terms i) :
    conj (A.coeff i u) = A.coeff i u := by simp [coeff,amplitude,entry]

lemma entry_sign (i : Index A.rank) (l : A.slot i) :
    (A.sign (A.basis i l) : ℂ) * A.entry i l =
      (∏ k, signIndex (i.2 k)) * A.entry i l := by
  have he := (A.action i.1.sector).signed i.1.column i.1.right i.2 l
  simp only [entry,sign,basis,signIndex]
  simpa only [Complex.ofReal_mul,Complex.ofReal_prod,Cartesian.sign,apply_ite Complex.ofReal,
    Complex.ofReal_neg,Complex.ofReal_one] using congrArg Complex.ofReal he

lemma coeff_sign (i : Fin n → Index A.rank) (u : A.Terms i) :
    (A.parityOf (A.word i u) : ℂ) * A.coeff i u = parity i * A.coeff i u := by
  rw [parityOf,Complex.ofReal_prod,coeff,amplitude,parity,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => A.entry_sign (i k) (u k)

/-- Finite per-site substitution into ordinary mixed words. -/
def mixing : Shell.Mixing (Index A.rank) A.Label := { terms := A.slot, atom := A.basis, weight := A.entry }

def lift (X : Shell.Forms A.Label) : CompactOS.Data A.rank :=
  fun {n} i => A.mixing.apply X n i

def combine {V : Type} [AddCommMonoid V] [Module ℂ V] (F : (Fin n → A.Label) → V)
    (i : Fin n → Index A.rank) := ∑ u : A.Terms i, A.coeff i u • F (A.word i u)

open CompactOS

lemma lift_eq (X : Shell.Forms A.Label) (i : Fin n → Index A.rank) :
    A.lift X i = A.combine (X n) i := rfl

lemma lift_apply (X : Shell.Forms A.Label) (i : Fin n → Index A.rank) (f : CoreTest n) :
    A.lift X i f = ∑ u : A.Terms i, A.coeff i u * X n (A.word i u) f := by
  rw [lift_eq,combine,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem lift_growth (X : Shell.Forms A.Label) (h : Shell.Channels X) :
    CompactOS.Growth (A.lift X) := by
  obtain ⟨C,p,hc,hg⟩ := h.mix A.mixing
  exact channel_growth C p hc hg

lemma empty (X : Shell.Forms A.Label) (i : Fin 0 → Index A.rank) (a : Fin 0 → A.Label)
    (f : CoreTest 0) : A.lift X i f = X 0 a f := by
  let : Unique (A.Terms i) := by unfold Terms Choices; infer_instance
  rw [lift_apply,Fintype.sum_unique,show A.word i default = a from Subsingleton.elim _ _]
  simp [coeff,amplitude]

lemma pair (X : Shell.Forms A.Label)
    (i : Fin n → Index A.rank) (j : Fin m → Index A.rank) (f : CoreTest (n+m)) :
    A.lift X (joined i j) f = ∑ u : A.Terms i, ∑ v : A.Terms j,
      A.coeff i u * A.coeff j v * X _ (joined (A.word i u) (A.word j v)) f := by
  rw [lift_apply]
  exact expand_pair A.slot i j A.basis A.entry (fun t => X _ t f)

end Family

end TensorOS.Cartesian
