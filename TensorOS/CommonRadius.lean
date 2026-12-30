module

public import TensorOS.TotalMajorant

@[expose] public section

/-!
# A common Cayley radius and explicit constants
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace Newton
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {s C H : ℝ} {d : ℕ}
    {f : (ι → ℕ) → ℂ} {w : ι → ℂ}

def inner (H : ℝ) := 1 - (2*H)⁻¹

lemma inner_control (h : 2 ≤ H) :
    0 ≤ inner H ∧ inner H < 1 ∧ 1/2 ≤ (inner H)^2 ∧ (1-inner H)⁻¹ = 2*H := by
  have hp : 0 < 2*H := by linarith
  have hr : (2*H)⁻¹ ≤ 1/4 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  have hh : 3/4 ≤ inner H := by unfold inner; linarith
  refine ⟨by linarith,sub_lt_self _ (by positivity),by nlinarith,?_⟩
  rw [inner,sub_sub_cancel,inv_inv]

lemma coord_le_inner {z : ℂ} (hz : z ∈ right) (h : 2 ≤ H)
    (hb : 2 + (1+‖z‖)^2/z.re ≤ H) : decay ‖coord z‖ ≤ (inner H)^2 := by
  have hr : decay ‖coord z‖ < 1 :=
    (Hardy.decay_mem (norm_nonneg _) (mem_ball_zero_iff.mp (coord_mem hz))).2
  have hp : 0 < H := by linarith
  have hu := inv_anti₀ (inv_pos.mpr (sub_pos.mpr hr)) ((avoid_boundary hz).trans hb)
  rw [inv_inv] at hu
  rw [inner,mul_inv]
  nlinarith [sq_nonneg H⁻¹]

def expense (C H : ℝ) (d k : ℕ) :=
  C * (5^d * (2 * (d.factorial:ℝ) * (2*H)^(d+1))) * (4*H)^k

theorem TotalGrowth.bound (h : TotalGrowth f C d) {z : ι → ℂ}
    (hz : z ∈ times ι) (hh : 2 ≤ H) (hb : ∀ i, 2 + (1+‖z i‖)^2/(z i).re ≤ H) :
    ‖extend f z‖ ≤ expense C H d (Fintype.card ι) := by
  obtain ⟨hs,hu,ha,hi⟩ := inner_control hh
  apply (h.disk_bound hs hu (w := coord ∘ z)
    (fun i => coord_le_inner (hz i) hh (hb i))).trans
  rw [expense,envelope,hi,show (2:ℝ)*(2*H) = 4*H by ring]

end Newton

end TensorOS
