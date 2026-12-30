module

public import TensorOS.PointStates
public import TensorWightman.TruncatedLimits
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Hankel kernels for a spacetime-constant scalar field

The two examples used below are atoms and the log-normal moment
sequence. The proof of positivity of the latter works entirely with
the power series of a positive kernel.
-/

noncomputable section
open Set Filter Topology
open scoped Real ComplexConjugate
open TensorWightman.QFT.Reconstruction (MatrixPositive)

namespace TensorOS.Moment

def Hankel (m : ℕ → ℝ) := MatrixPositive (fun i j => (m (i+j) : ℂ))

lemma sum_positive {ι I : Type} (s : Finset ι) (K : ι → I → I → ℝ)
    (h : ∀ t, MatrixPositive (fun i j => (K t i j : ℂ))) :
    MatrixPositive (fun i j => (↑(∑ t ∈ s, K t i j) : ℂ)) := by
  intro α p a c
  choose b hb he using fun t => h t p a c
  refine ⟨∑ t ∈ s, b t, Finset.sum_nonneg fun t _ => hb t, ?_⟩
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => he t

lemma scale_positive {I : Type} {K : I → I → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (h : MatrixPositive (fun i j => (K i j : ℂ))) :
    MatrixPositive (fun i j => (↑(w * K i j) : ℂ)) := by
  intro α p a c
  obtain ⟨z,hz,he⟩ := h p a c
  refine ⟨w*z, mul_nonneg hw hz, ?_⟩
  rw [Complex.ofReal_mul, ← he]
  simp only [Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma product_positive {I : Type} (f : I → ℝ) :
    MatrixPositive (fun i j => (↑(f i * f j) : ℂ)) := by
  apply matrix_of_vectors (fun i => (f i : ℂ))
  intro i j
  rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]

lemma Hankel.add {m r : ℕ → ℝ} (hm : Hankel m) (hr : Hankel r) :
    Hankel (fun n => m n + r n) := by
  intro α p a c
  obtain ⟨u,hu,he⟩ := hm p a c
  obtain ⟨v,hv,hf⟩ := hr p a c
  refine ⟨u+v, add_nonneg hu hv, ?_⟩
  simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, he, hf]

lemma Hankel.div {m : ℕ → ℝ} (hm : Hankel m) {z : ℝ} (hz : 0 < z) :
    Hankel (fun n => m n / z) := by
  simp only [div_eq_inv_mul]
  exact scale_positive (K := fun i j : ℕ => m (i+j)) (inv_nonneg.mpr hz.le) hm

def atoms {ι : Type} [Fintype ι] (x d : ι → ℝ) (n : ℕ) := ∑ j, d j * x j ^ n

theorem atoms_positive {ι : Type} [Fintype ι] (x d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Hankel (atoms x d) := by
  apply sum_positive Finset.univ (fun t i j => d t * x t ^ (i+j))
  intro t
  simp only [pow_add]
  exact scale_positive (K := fun i j : ℕ => x t ^ i * x t ^ j) (hd t)
    (product_positive fun i => x t ^ i)

def fast (n : ℕ) := Real.exp ((n : ℝ)^2)

lemma fast_zero : fast 0 = 1 := by simp [fast]

/-- The factor exp(2ij) is the limit of sums of positive rank-one kernels. -/
theorem fast_positive : Hankel fast := by
  let f (k i : ℕ) := fast i * (i : ℝ)^k
  let a (k : ℕ) := (2:ℝ)^k / k.factorial
  let K (k i j : ℕ) := a k * (f k i * f k j)
  intro α s p c
  refine MatrixPositive.limit (L := atTop) (K := fun i j => (fast (i+j) : ℂ))
    (B := fun N i j =>
    (↑(∑ k ∈ Finset.range N, K k i j) : ℂ)) ?_ ?_ s p c
  · filter_upwards with N
    exact sum_positive _ K fun k =>
      scale_positive (K := fun i j => f k i * f k j) (show 0 ≤ a k by unfold a; positivity) (product_positive (f k))
  intro i j
  apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto (fun N => ∑ k ∈ Finset.range N, K k i j) atTop (𝓝 (fast (i+j))) from ?_)
  have he : HasSum (fun k : ℕ => (2*(i:ℝ)*j)^k / k.factorial)
      (Real.exp (2*i*j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := (he.mul_left (fast i * fast j)).tendsto_sum_nat
  rw [show fast (i+j) = fast i * fast j * Real.exp (2*i*j) by
    unfold fast
    rw [← Real.exp_add, ← Real.exp_add, Nat.cast_add]
    congr 1
    ring]
  apply h.congr'
  filter_upwards with N
  exact Finset.sum_congr rfl fun k _ => by
    simp only [K, a, f, mul_pow]
    ring

end TensorOS.Moment
