module

public import TensorOS.MasslessCluster
public import TensorOS.MasslessOrders
public import TensorOS.PointBoundary

@[expose] public section

/-!
# Construction from point functions without an assumed Minkowski partner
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


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

open ComponentData (Kernels WightmanAxioms)

lemma growth (p : ℕ) : PointOS.Growth (density p) := by
  intro T _
  have hc : 0 < cost p p := zero_lt_one.trans_le (one_le_cost ..)
  refine ⟨cost p p,p,p,hc,?_⟩
  intro n hn i _ x δ hx
  have hd := hx.pos
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hu : δ⁻¹ ≤ (1+‖x‖)/δ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hd.le
  change ‖(value p x : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (upper p p (by omega) hn hd (Shell.of_spacing hx)).trans
  rw [mul_pow (cost p p),← pow_mul,Nat.mul_comm p n,pow_mul (n:ℝ)]
  gcongr

theorem axioms (p : ℕ) : PointOS.Axioms (density p) := by
  refine ⟨?_,?_,?_,positive p,?_,growth p⟩
  · intro i
    simp [density,value,empty]
  · intro n i
    exact Complex.continuous_ofReal.comp_continuousOn (continuous p)
  · intro n U hu v i x _
    let _ : Unique (Indices i) := by unfold Indices; infer_instance
    have hentry (b : Indices i) : tensorEntry (liftMat U) i b = 1 := by
      simp [tensorEntry,rank]
    have he : array (move U v x) = array x := by
      funext a b
      simp only [array,move,covariance_shift,covariance_rotation hu]
    rw [Fintype.sum_unique,hentry,one_mul]
    exact congrArg (fun u => (↑(moment u ^ p) : ℂ)) he
  intro n σ i x _
  exact congrArg (fun t : ℝ => ((t^p:ℝ) : ℂ))
    (moment_congr σ (array (rearrange σ x)) (array x) fun _ _ => rfl)

/-- The arbitrary diagonal values drop out for every flat test. -/
def hierarchy (p : ℕ) : Distributions rank :=
  PointOS.integrate (axioms p).input.regular

theorem full (p : ℕ) : FullDensity (hierarchy p) (density p) := (axioms p).input.full

theorem euclidean (p : ℕ) : Euclidean (hierarchy p) :=
  (axioms p).input.basic.with_cluster (cluster p (axioms p).input.basic (full p).ordered)

theorem original (p : ℕ) : OriginalGrowth (hierarchy p) := (axioms p).original

theorem wightman (p : ℕ) : ∃! B : Kernels rank,
    FullBoundary (hierarchy p) B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_original (euclidean p) (original p)

end TensorOS.Gaussian
