module

public import TensorOS.TimeNorm
public import TensorOS.PointBoundary

@[expose] public section

/-!
# Diagonal tests for clustering and an energy gap on unsmeared words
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


namespace TensorOS.PointOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

open scoped InnerProductSpace
open ComponentData (Kernels WightmanAxioms)
variable {B : Kernels r} {s μ : ℝ}

def centered (A : Schwinger r) (t : ℝ) (a b : Word r) :=
  pointGap A a b t - conj (A a.labels a.config) * A b.labels b.config

def Small (A : Schwinger r) (s : ℝ) :=
  ∀ (a : Word r) (j : ℕ), ∃ k : ℕ, (centered A (k*s) a a).re < 1/((j:ℝ)+1)

def Gap (A : Schwinger r) (s μ : ℝ) :=
  ∀ a : Word r, (centered A s a a).re ≤ Real.exp (-(s*μ)) * (centered A 0 a a).re

section
variable (e : E2 S) (et : E1a S) (u : Normalized S) (h : OrderedDensity S A)
include u h

lemma centered_gram (a b : Word r) (hs : 0 ≤ s) :
    ⟪e.residual et (s/2) (e.state a),e.residual et (s/2) (e.state b)⟫_ℂ =
      centered A s a b := by
  have hv : ⟪e.omega,e.omega⟫_ℂ = 1 := (e.packet_mean (emptyPacket r)).trans (u _ _)
  have ht := div_nonneg hs zero_le_two
  have hm (a : Word r) : ⟪e.omega,e.heat et (s/2) (e.state a)⟫_ℂ = A a.labels a.config := by
    rw [← e.heat_symmetric et ht,e.heat_omega et ht,e.state_mean h]
  have hc : ⟪e.heat et (s/2) (e.state a),e.omega⟫_ℂ = conj (A a.labels a.config) := by
    rw [← inner_conj_symm,hm]
  rw [E2.residual_apply,E2.residual_apply,e.state_mean h,e.state_mean h,inner_sub_left,
    inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_left,inner_smul_left,
    inner_smul_right,hv,hm,hc,e.heat_square et hs,e.heat_state et h _ hs,
    e.point_inner h,centered,pointGap_eq A _ _ hs]
  ring

lemma centered_norm (a : Word r) (hs : 0 ≤ s) :
    ‖e.residual et (s/2) (e.state a)‖^2 = (centered A s a a).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),centered_gram e et u h _ _ hs]
  rfl

theorem fixed_iff (hs : 0 < s) : e.fixed et = e.vacuum ↔ Small A s := by
  rw [e.total_fixed_iff et (e.state_total h) hs]
  simp only [centered_norm e et u h _ (mul_nonneg (Nat.cast_nonneg _) hs.le),Small]

theorem suppression_iff (hs : 0 < s) : e.Suppression et s μ ↔ Gap A s μ := by
  rw [e.total_step_iff et (e.state_total h) hs
    (fun a k => ⟨_,e.heat_state et h a (by positivity)⟩)]
  have hz (a : Word r) :
      ‖e.residual et 0 (e.state a)‖^2 = (centered A 0 a a).re :=
    by simpa only [zero_div] using centered_norm e et u h a le_rfl
  simp only [centered_norm e et u h _ hs.le,hz,Gap]

end

theorem small_iff (d : OrderedDensity S A) (h : Basic S) (hs : 0 < s) :
    Small A s ↔ E4 S :=
  (fixed_iff h.positive h.invariance.translation h.normalized d hs).symm.trans
    (E2.fixed_cluster h.positive h.invariance.translation h.normalized h.invariance h.symmetry)

theorem grid_iff (d : OrderedDensity S A) (h : Basic S) (hs : 0 < s) :
    Gap A s μ ↔ GridGap S s μ :=
  (suppression_iff h.positive h.invariance.translation h.normalized d hs).symm.trans
    (E2.packet_step_iff h.positive h.invariance.translation h.normalized hs)

theorem energy_iff (d : OrderedDensity S A) (b : FullBoundary S B) (w : WightmanAxioms B)
    (hs : 0 < s) (μ : ℝ) : EnergyGap w μ ↔ Gap A s μ :=
  (b.gap w hs μ).trans (grid_iff d (b.axioms w).1.basic hs).symm

theorem gap_reconstruction (a : Axioms A) (g : Gap A s μ) (hs : 0 < s) (hm : 0 < μ) :
    ∃! B : Kernels r, Boundary A B ∧ OutputGrowth B ∧
      ∃ w : WightmanAxioms B, EnergyGap w μ := by
  have d := a.input.full
  have ge := (grid_iff d.ordered a.input.basic hs).mp g
  obtain ⟨B,⟨b,w,hb⟩,_⟩ := tensor_os_original (a.input.basic.gapped ge hs hm) a.original
  exact ⟨B,⟨(boundary_iff d).mpr b,hb,w,(b.gap w hs μ).mpr ge⟩,
    fun _ t => ((boundary_iff d).mp t.1).unique b⟩

end TensorOS.PointOS
