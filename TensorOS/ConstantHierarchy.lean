module

public import TensorOS.MomentKernels
public import TensorOS.ReadingGrowth
public import TensorOS.LaplaceCriterion
public import TensorWightman.ScalarCore
public import TensorWightman.Evaluation

@[expose] public section

/-!
# Constant distributions from moments

There is no cluster assumption here. A positive normalized Hankel
sequence gives a basic hierarchy. A restriction estimate holds at
each fixed order, with no control required across the orders.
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

namespace TensorOS.Moment
open MeasureTheory
open scoped Forward
open Scalar (rank label)
open RealDiagonal
variable {m r : ℕ → ℝ} {n : ℕ}

def mass (n : ℕ) : Test n →L[ℂ] ℂ := SchwartzMap.integralCLM ℂ volume

/-- One species of rank zero with constant density m(n). -/
def hierarchy (m : ℕ → ℝ) : Distributions rank := fun {n} _ =>
  (m n : ℂ) • (mass n).comp
    (zeroDiagonal n).subtypeL

lemma value (i : Fin n → Index rank) (f : ZeroTest n) :
    hierarchy m i f = (m n : ℂ) * ∫ x, f.val x := rfl

theorem normalized (h : m 0 = 1) : Normalized (hierarchy m) := by
  intro i f
  rw [value, h, Complex.ofReal_one, one_mul, Measure.volume_pi_eq_dirac
    (x := (0 : Events 0)), integral_dirac]

theorem invariance (m : ℕ → ℝ) : E1 (hierarchy m) where
  translation := by
    intro n i v f g he
    rw [value, value, ← integral_add_right_eq_self (fun x => f.val x) (fun _ => v)]
    exact congrArg ((m n : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun x => (he x).symm))
  rotation := by
    intro n i U hu f g he
    let _ : Unique (Indices i) := by unfold Indices; infer_instance
    have hentry (b : Indices i) : tensorEntry (liftMat U) i b = 1 := by
      simp [tensorEntry,Scalar.rank]
    rw [Fintype.sum_unique, hentry, one_mul, value, value,
      ← (motion_volume hu 0 n).integral_comp (motion hu 0 n).measurableEmbedding]
    refine congrArg ((m n : ℂ) * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
    rw [he]
    change f.val (fun j => U *ᵥ x j + 0) = _
    simp only [add_zero]

theorem symmetry (m : ℕ → ℝ) : E3 (hierarchy m) := by
  intro n i σ f g he
  rw [value, value, ← (rearrange_volume σ.symm).integral_comp
    (rearrange σ.symm).toHomeomorph.measurableEmbedding (fun x => f.val x)]
  exact congrArg ((m n : ℂ) * ·) (integral_congr_ae (ae_of_all _ he))

lemma matrix_entry (a b : Packet rank) :
    reflectedForm (hierarchy m) a b = (m (a.size+b.size) : ℂ) *
      (conj (∫ x, a.test x) * ∫ y, b.test y) := by
  rw [reflectedForm,show parity a.labels = 1 by simp [parity,Scalar.rank],one_mul,value]
  exact congrArg ((m _ : ℂ) * ·) (integral_reflected _ _)

theorem positive (h : Hankel m) : E2 (hierarchy m) := by
  intro α s a c
  obtain ⟨z,hz,he⟩ := h s (fun j => (a j).size) (fun j => c j * ∫ x, (a j).test x)
  refine ⟨z,hz,Eq.trans ?_ he⟩
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_entry, map_mul]
  ring

theorem basic (h : Hankel m) (h₀ : m 0 = 1) : Basic (hierarchy m) :=
  ⟨normalized h₀, invariance m, positive h, symmetry m⟩

open Forward (carrier)

theorem laplace (m : ℕ → ℝ) : LaplaceBound (hierarchy m) := by
  intro n i
  let L : RawTest n →L[ℂ] ℂ := (m n : ℂ) • pointEvaluation 0
  refine ⟨L.toSeminorm, L.continuous.norm, fun f p hp => ?_⟩
  have hz : 0 ∈ carrier (afterFirst n) := by
    exact ⟨fun _ => ⟨le_rfl,by simp [mink, Pairing.dot]⟩,fun _ _ => rfl⟩
  change ‖hierarchy m i f‖ ≤ ‖(m n : ℂ) * p 0‖
  rw [value, hp.agrees 0 hz, Laplace.transform]
  simp

theorem reading (P : ProbeFamily) (i : Fin n → Index rank) (t : Target n) (k : ℕ) :
    readings P (hierarchy m) i t k = |m (n+n)| := by
  rw [readings, value, (P.regular t k).1.total, mul_one, Complex.norm_real, Real.norm_eq_abs]

end TensorOS.Moment
