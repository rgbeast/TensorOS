module

public import TensorOS.ComplexCharts

@[expose] public section

/-!
# A single-valued holomorphic continuation through all Wick charts

The inner sum transports every tensor index. A point on a chart
overlap projects to a Wick point in both charts. Uniqueness there gives
agreement throughout the complex overlap.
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
namespace Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

namespace Chart
variable (p q : Chart n)

def branch (F : AnalyticData.Family r) (i : Fin n → Index r) (z : ComplexPoints n) :=
  (factors i)⁻¹ * ∑ b : Indices i, tensorEntry (liftMat p.matrix) i b *
    (factors (reindex i b ∘ p.perm) * F (reindex i b ∘ p.perm) (p.change z))

lemma branch_wick (F : AnalyticData.Family r) (i : Fin n → Index r) (x : Events n) :
    p.branch F i (wick x) = (factors i)⁻¹ * p.value (euclideanTrace F) i x := by
  simp only [branch,change_wick,value,euclideanTrace]

lemma holo (hf : Holomorphic F) (i : Fin n → Index r) :
    DifferentiableOn ℂ (p.branch F i) p.region := by
  unfold branch
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.fun_sum fun b _ =>
    (((hf _).comp p.change.differentiable.differentiableOn
      (mapsTo_preimage _ _)).const_mul _).const_mul _

lemma branch_trace (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) (hx : x ∈ p.patch) :
    p.branch F i (wick x) = (factors i)⁻¹ * gather F i x := by
  rw [branch_wick,gather_chart h hf e e₃ p i hx]

lemma branch_agrees (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : EqOn (p.branch F i) (q.branch F i) (p.region ∩ q.region) :=
  p.intersection_unique q ((p.holo hf i).mono inter_subset_left)
    ((q.holo hf i).mono inter_subset_right) fun _ hx =>
      (p.branch_trace h hf e e₃ i hx.1).trans (q.branch_trace h hf e e₃ i hx.2).symm

lemma base_branch (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : EqOn ((base n).branch F i) (F i) (tube n) := by
  apply wick_unique (by simpa only [base_region] using (base n).holo hf i) (hf i)
  intro x hx
  rw [branch_trace _ h hf e e₃ i (by rwa [base_patch]),gather_ordered h hf e e₃ i hx,
    euclideanTrace,inv_mul_cancel_left₀ (factors_ne i)]

end Chart

def atlas (F : AnalyticData.Family r) : AnalyticData.Family r := by
  classical
  exact fun i z => if hz : ∃ p : Chart _, z ∈ p.region then hz.choose.branch F i z else 0

theorem atlas_branch (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (p : Chart n) (i : Fin n → Index r) : EqOn (atlas F i) (p.branch F i) p.region := by
  intro z hz
  have hh : ∃ q : Chart n, z ∈ q.region := ⟨p,hz⟩
  rw [atlas,dite_eq_left hh]
  exact hh.choose.branch_agrees p h hf e e₃ i ⟨hh.choose_spec,hz⟩

theorem atlas_holomorphic (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : DifferentiableOn ℂ (atlas F i) (rotated n) := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  have hh := (p.holo hf i).congr (atlas_branch h hf e e₃ p i)
  exact (hh.differentiableAt (p.region_open.mem_nhds hp)).differentiableWithinAt

lemma atlas_eq (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : EqOn (atlas F i) (F i) (tube n) := by
  apply EqOn.trans _ (Chart.base_branch h hf e e₃ i)
  rw [← Chart.base_region]
  exact atlas_branch h hf e e₃ _ _

theorem atlas_trace (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    (i : Fin n → Index r) : euclideanTrace (atlas F) i = gather F i := by
  funext x
  by_cases hx : Injective x
  · obtain ⟨p,hp⟩ := Chart.cover x hx
    rw [euclideanTrace,atlas_branch h hf e e₃ p i (p.region_wick.mpr hp),
      p.branch_trace h hf e e₃ i hp,mul_inv_cancel_left₀ (factors_ne i)]
  · have hn : ¬∃ p : Chart n, wick x ∈ p.region :=
      fun hp => hx (wick_rotated.mp (mem_iUnion.mpr hp))
    simp only [euclideanTrace,atlas,dite_eq_right hn,mul_zero,gather,fromOrdered,dite_eq_right hx]

theorem tube_analytic (hr : AnalyticData.Represents F B) (i : Fin n → Index r) :
    AnalyticOnNhd ℂ (F i) (tube n) :=
  (Forward.kernel_analytic _ (B i)).congr (Forward.domain_open _) (hr i).agrees.symm

lemma Chart.analytic (p : Chart n) (hr : AnalyticData.Represents F B)
    (i : Fin n → Index r) : AnalyticOnNhd ℂ (p.branch F i) p.region := by
  intro z hz
  let j := fun b : Indices i => reindex i b ∘ p.perm
  let c := fun b : Indices i => tensorEntry (liftMat p.matrix) i b
  let term := fun b : Indices i => fun w => c b * (factors (j b) * F (j b) (p.change w))
  have ht (b : Indices i) (_ : b ∈ Finset.univ) : AnalyticAt ℂ (term b) z :=
    (analyticAt_const (v := c b)).mul ((analyticAt_const (v := factors (j b))).mul
      ((tube_analytic hr (j b) (p.change z) hz).comp (p.change.analyticAt z)))
  apply ((analyticAt_const (v := (factors i)⁻¹)).mul (Finset.univ.analyticAt_sum ht)).congr
  filter_upwards with w
  rw [Pi.mul_apply,Finset.sum_apply]
  rfl

/-- Actual convergent expansions are inherited from the Fourier–Laplace kernel. -/
theorem atlas_analytic (h : Matches S F) (hr : AnalyticData.Represents F B)
    (e : E1 S) (e₃ : E3 S) (i : Fin n → Index r) :
    AnalyticOnNhd ℂ (atlas F i) (rotated n) := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  exact ((p.analytic hr i).congr p.region_open
    (atlas_branch h (represented_holomorphic hr) e e₃ p i).symm) z hp

theorem atlas_represents (h : Matches S F) (hr : AnalyticData.Represents F B)
    (e : E1 S) (e₃ : E3 S) : AnalyticData.Represents (atlas F) B :=
  fun i =>
    have hu := atlas_eq h (represented_holomorphic hr) e e₃ i
    ⟨(hr i).supported,(hr i).boundary.congr hu.symm,hu.trans (hr i).agrees⟩

end Separated

end TensorOS
