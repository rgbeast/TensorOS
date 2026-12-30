module

public import TensorOS.MomentKernels
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

@[expose] public section

/-!
# Real kernels with positive matrices over the complex numbers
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

variable {I J : Type} {K L : I → I → ℝ}

def Positive (K : I → I → ℝ) := MatrixPositive (fun i j => (K i j : ℂ))

namespace Positive

lemma mul (h : Positive K) (g : Positive L) :
    Positive (fun i j => K i j * L i j) := by
  let A : EuclideanStates.ReflectionData I := ⟨fun i j => (K i j : ℂ),h⟩
  let B : EuclideanStates.ReflectionData I := ⟨fun i j => (L i j : ℂ),g⟩
  unfold Positive
  apply matrix_of_vectors (fun i => TensorProduct.tmul ℂ (A.vector i) (B.vector i))
  intro i j
  rw [TensorProduct.inner_tmul,A.inner,B.inner,Complex.ofReal_mul]

lemma pow (h : Positive K) (k : ℕ) : Positive (fun i j => (K i j)^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    intro α s p c
    simpa only [one_mul] using Moment.product_positive (fun _ : I => 1) s p c
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

lemma term (h : Positive K) (n : ℕ) :
    Positive (fun i j => (K i j)^n / n.factorial) := by
  simp only [div_eq_inv_mul]
  exact Moment.scale_positive (K := fun i j => (K i j)^n)
    (w := (n.factorial:ℝ)⁻¹) (by positivity) (h.pow n)

lemma exp (h : Positive K) : Positive (fun i j => Real.exp (K i j)) := by
  intro α s p c
  refine MatrixPositive.limit (L := atTop) (K := fun i j => (Real.exp (K i j) : ℂ))
    (B := fun N i j => (↑(∑ k ∈ Finset.range N, (K i j)^k / k.factorial) : ℂ))
    ?_ ?_ s p c
  · filter_upwards with N
    exact Moment.sum_positive (Finset.range N)
      (fun (k : ℕ) i j => (K i j)^k / (k.factorial : ℝ)) (fun k => h.term k)
  intro i j
  have he : HasSum (fun k : ℕ => (K i j)^k / k.factorial)
      (Real.exp (K i j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp he.tendsto_sum_nat

lemma aggregate (h : Positive K) {D : J → Type}
    [∀ j, Fintype (D j)] (x : ∀ j, D j → I) (w : ∀ j, D j → ℝ) :
    Positive (fun a b => ∑ i, ∑ j, w a i * w b j * K (x a i) (x b j)) := by
  let P : EuclideanStates.ReflectionData I := ⟨fun i j => (K i j : ℂ),h⟩
  let v j := ∑ k, (w j k : ℂ) • P.vector (x j k)
  unfold Positive
  apply matrix_of_vectors v
  intro i j
  have he (a b : I) : ⟪P.vector a,P.vector b⟫_ℂ = (K a b : ℂ) := P.inner a b
  unfold v
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,he,Complex.conj_ofReal,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc,mul_left_comm]

lemma scaled (h : Positive K) {w : ℝ} (hw : 0 ≤ w) : Positive (fun i j => w * K i j) :=
  Moment.scale_positive hw h

end Positive

end TensorOS.Gaussian
