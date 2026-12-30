module

public import TensorOS.Reconstruction
public import TensorWightman.PointwiseSupport

@[expose] public section

/-!
# A real Euclidean distribution criterion using a Fourier–Laplace seminorm

Only compact tests in the open time-ordered chamber are compared. A
representative can be any joint Schwartz function with the prescribed
values on the relative momentum cone, including its zero total momentum
constraint. This condition involves no choice of a Minkowski distribution.
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace TensorOS
open MeasureTheory
open JointVacuum (relative TailSupport ShiftInvariant)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
namespace Laplace
variable {f g : ZeroTest n} {p q : RawTest n} {T : JointVacuum.Functional n}

/-- A Fourier transform in the spatial variables and a Laplace transform
in the successive time differences. The first momentum vanishes on the cone. -/
def transform (f : ZeroTest n) (u : Points n) :=
  ∫ x, f.val x * Complex.exp (Cone.exponent n (Multi.delta n (Forward.asFour n x)) u)

structure Represents (f : ZeroTest n) (p : RawTest n) : Prop where
  compact : HasCompactSupport ⇑f.val
  ordered : tsupport ⇑f.val ⊆ chronological n
  agrees : ∀ u ∈ carrier (afterFirst n), p u = transform f u

lemma exponent_eq (x : Events n) :
    Cone.exponent n (Multi.delta n (Forward.asFour n x)) = complexPhase n (wick x) := by
  rw [wick_asFour,Forward.wick_phase]

lemma integrable (hf : HasCompactSupport ⇑f.val) (u : Points n) :
    Integrable (fun x => f.val x * Complex.exp (Cone.exponent n
      (Multi.delta n (Forward.asFour n x)) u)) := by
  apply Continuous.integrable_of_hasCompactSupport _ hf.mul_right
  simp_rw [exponent_eq]
  exact f.val.continuous.mul (Complex.continuous_exp.comp
    (((complexPhase n).continuous.comp (wick_continuous n)).clm_apply continuous_const))

lemma zero (n : ℕ) {p : RawTest n} (hp : ∀ u ∈ carrier (afterFirst n), p u = 0) :
    Represents (0 : ZeroTest n) p := by
  refine ⟨?_,?_,fun u hu => ?_⟩
  · simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Events n → ℂ))
  · simp
  · simp [hp u hu,transform]

lemma Represents.add (h : Represents f p) (k : Represents g q) :
    Represents (f+g) (p+q) := by
  refine ⟨h.compact.add k.compact,(tsupport_add _ _).trans (union_subset h.ordered k.ordered),?_⟩
  intro u hu
  change p u + q u = _
  rw [h.agrees u hu,k.agrees u hu]
  unfold transform
  rw [← integral_add (integrable h.compact u) (integrable k.compact u)]
  exact integral_congr_ae (ae_of_all _ fun x => (add_mul (f.val x) (g.val x) _).symm)

lemma Represents.smul (h : Represents f p) (c : ℂ) : Represents (c • f) (c • p) := by
  have he : tsupport ⇑(c • f).val ⊆ tsupport ⇑f.val := by
    apply tsupport_comp_subset (g := fun z : ℂ => c * z) (mul_zero _)
  refine ⟨h.compact.of_isClosed_subset (isClosed_tsupport _) he,he.trans h.ordered,?_⟩
  intro u hu
  change c * p u = _
  rw [h.agrees u hu,transform,transform,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (mul_assoc c (f.val x) _).symm)

end Laplace

def LaplaceBound (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ P : Seminorm ℂ (RawTest n), Continuous P ∧
    ∀ (f : ZeroTest n) (p : RawTest n), Laplace.Represents f p → ‖S i f‖ ≤ P p

end TensorOS
