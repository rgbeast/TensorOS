module

public import TensorOS.ScanProduct
public import TensorOS.MovingSpectrum
public import TensorOS.SlabSpectrum

@[expose] public section

/-!
# Accuracy of product probes in the reflection Hilbert norm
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


namespace TensorOS.Scan

open TopologicalSpace Metric
open scoped InnerProductSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Tag : Type} {r : Tag → ℕ} {A : Schwinger r} {S : Distributions r}

open CompactOS MeasureTheory
variable (e : E2 S) (h : OrderedDensity S A) (p : E1 S)
variable {x : Pos n} (i : Fin n → Index r)

def chain (x : Pos n) (i : Fin n → Index r) (j k : ℕ) : Chain r :=
  ⟨n,i,(productAt x j k).toSlab⟩

def samples (x : Pos n) (i : Fin n → Index r) (j k : ℕ) :=
  e.vector (chain x i j k).packet

include h in
lemma probe_error (a : ProbeProduct n) {z : Events n} {L : ℝ}
    (hb : ∀ y ∈ tsupport ⇑a.test, ‖e.point i y - e.point i z‖ ≤ L) :
    ‖e.vector (⟨n,i,a.toSlab⟩ : Chain r).packet - e.point i z‖ ≤ L := by
  let b := (⟨n,i,a.toSlab⟩ : Chain r).packet
  have hi : Integrable (fun y => a.test y • e.point i y) :=
    e.weightedPoint_integrable h (a := b) a.normalized.compact
  have hj := a.test.continuous.integrable_of_hasCompactSupport (μ := volume) a.normalized.compact
  have he : (∫ y, a.test y • e.point i z) = e.point i z := by
    rw [integral_smul_const,a.normalized.total,one_smul]
  rw [e.integral_representation h (a := b) a.normalized.compact]
  change ‖(∫ y, a.test y • e.point i y) - e.point i z‖ ≤ L
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub hi (hj.smul_const _)]
  have hm : (∫ y, ‖a.test y‖ * L) = L := by rw [integral_mul_const,a.normalized.mass,one_mul]
  refine (norm_integral_le_of_norm_le (hj.norm.mul_const L) ?_).trans_eq hm
  filter_upwards with y
  rw [← smul_sub,norm_smul]
  by_cases hy : a.test y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hb y (subset_tsupport _ hy)) (norm_nonneg _)

lemma around [CompleteSpace H] (x : Pos n) {v : Events n → H} {F : ProbeProduct n → H}
    (hc : AnalyticAt ℝ v x.val)
    (hb : ∀ (a : ProbeProduct n) (z : Events n) (L : ℝ),
      (∀ y ∈ tsupport ⇑a.test, ‖v y - v z‖ ≤ L) → ‖F a - v z‖ ≤ L)
    (u : ℕ → ℕ) (m : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^m •
      (F (productAt x (u k) k) - v (center x (u k) k))) atTop (𝓝 0) := by
  obtain ⟨C,V,hV,hc⟩ := (hc.contDiffAt (n := 1)).exists_lipschitzOnWith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (width_limit m).mul_const (C:ℝ)
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [shrink x u hV,(converges x u).eventually hV] with k hk hy
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc,mul_comm _ (C:ℝ)]
  refine mul_le_mul_of_nonneg_left (hb (productAt x (u k) k) _ _ ?_) (by positivity)
  intro y h₁
  rw [← dist_eq_norm]
  exact (hc.dist_le_mul y (hk h₁) _ hy).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp (product_close x _ _ h₁)) C.property)

include h p in
lemma accurate (x : Pos n) (u : ℕ → ℕ) (m : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^m •
      (samples e x i (u k) k - e.point i (center x (u k) k))) atTop (𝓝 0) := by
  exact around x (v := e.point i)
    (F := fun a => e.vector (⟨n,i,a.toSlab⟩ : Chain r).packet)
    (e.point_analytic h p i _ x.property) (fun a _ _ => probe_error e h i a) u m

include h p in
theorem product_tracks (x : Pos n) : Tracks x (e.point i) (samples e x i) :=
  fun j => accurate e h p i x (fun _ => j)

include h p in
theorem samples_limit (x : Pos n) (u : ℕ → ℕ) :
    Tendsto (fun k => samples e x i (u k) k) atTop (𝓝 (e.point i x.val)) := by
  have hh := (accurate e h p i x u 0).add ((e.point_cont h i x.property).tendsto.comp
    (converges x u))
  simpa [Function.comp_def] using hh

end TensorOS.Scan
