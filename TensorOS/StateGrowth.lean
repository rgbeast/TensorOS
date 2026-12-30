module

public import TensorOS.ClockWeights
public import TensorOS.TemporalCriterion

@[expose] public section

/-!
# An exact growth test on positive-time states with first insertion fixed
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
namespace PositiveClock
open Complex (I)
open Metric
open Newton (disk asComplex)
open Sites
variable {n m : ℕ} {z : Fin n → ℂ} {w : Fin m → ℂ}
open JointVacuum (join_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {i : Fin n → Index r} {j : Fin m → Index r} {x : Events n} {y : Events m}
open Chronos

lemma centered (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (i : Fin (n+1) → Index r) (x : Events (n+1))
    {z : Fin (n+1) → ℂ} (hz : z ∈ Chronos.tube (n+1)) :
    extension A i (center x) (anchor z) = extension A i x z := by
  rw [anchor,move_invariant,← spatial_invariant h et e i x hz (-x 0)]
  have he : ∀ j, spatial (center x j) = spatial (x j + -x 0) := by
    intro j
    change spatial (spatial _) = _
    simp only [spatial,Pi.sub_apply,time_time,sub_self,time_zero,sub_zero]
  rw [(qualitative h et e i).spatial_eq he]

lemma first_lower {z : Fin (n+1) → ℂ} {δ : ℝ} (hz : z 0 = 1) (hd : 0 < δ) (hm : Margin δ z) :
    ∀ j, 1 ≤ (z j).re := by
  intro j
  have he := (show StrictMono (fun j => (z j).re) from margin_mem hd hm).monotone (Fin.zero_le j)
  simpa [hz] using he

/-- Only a diagonal norm is tested. No restriction at all on how the
constants and exponents grow with word length. -/
def StateBound (e : E2 S) : Prop :=
  ∀ {n : ℕ} (i : Fin (n+1) → Index r), ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ (x : Events (n+1)), x 0 = 0 → (∀ j, x j 0 = 0) →
    ∀ (z : Fin (n+1) → ℂ), z 0 = 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Margin δ z →
      ‖ket i x e z‖^2 ≤ C * weight δ x z ^ N

variable (u : Normalized S) (et : E1 S) (e : E2 S)
include u et

theorem of_temporal (h : TemporalBound S) : StateBound e := by
  intro n i
  obtain ⟨C,N,hc,hb⟩ := h (joined i i)
  refine ⟨C,N,hc,fun x _ _ z hz δ hd hu hm => ?_⟩
  have hl := first_lower hz hd hm
  have hw : z ∈ window _ := ⟨margin_mem hd hm,fun j => zero_lt_one.trans_le (hl j)⟩
  rw [norm_sq (e.ordered u et) et.translation e i x hw]
  apply (hb _ _ δ hd hu (pair_margin (fun j => hu.trans (hl j)) hm hd)).trans
  have h0 := zero_le_one.trans (weight_one (x := joined x x) (z := pair (conj ∘ z) z) hd)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (pair_weight _ x z) _) hc.le

theorem StateBound.temporal (h : StateBound e) : TemporalBound S := by
  intro n i
  cases n with
  | zero => exact (Chronos.empty _ _).bound
  | succ n =>
    obtain ⟨C,N,hc,hb⟩ := h i
    refine ⟨C*2^N+1,N,by positivity,fun x z δ hd hu hm => ?_⟩
    have hw : anchor z ∈ window _ :=
      ⟨margin_mem hd (anchor_margin hm),fun j =>
        zero_lt_one.trans_le (first_lower (anchor_zero z) hd (anchor_margin hm) j)⟩
    have ha := e.ordered u et
    rw [← centered ha et.translation e i x (margin_mem hd hm)]
    apply (dominated ha et.translation e i _ u hw).trans
    have hb' := hb (center x) (by simp [center,spatial]) (fun j => spatial_zero _)
      (anchor z) (anchor_zero z) δ hd hu (anchor_margin hm)
    have hl := hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (weight_one hd)) (anchor_weight hd x z) N) hc.le)
    rw [mul_pow] at hl
    have hh := one_le_pow₀ (weight_one (x := x) (z := z) hd) (n := N)
    nlinarith [sq_nonneg (‖ket i (center x) e (anchor z)‖-1/2)]

theorem state_iff : StateBound e ↔ TemporalBound S :=
  ⟨fun h => h.temporal u et e,of_temporal u et e⟩

end PositiveClock

end TensorOS
