module

public import TensorOS.StateAnalyticity
public import TensorOS.DecayGerm
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Returning to each direction while all configurations approach one point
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

abbrev Pos (n : ℕ) := ↥(positiveTimes n)
abbrev Centers := ∀ n, Pos n

def direction (k : ℕ) := (Nat.unpair k).1

theorem returns (j : ℕ) : ∃ᶠ k in atTop, direction k = j := by
  refine frequently_atTop.2 fun k => ⟨Nat.pair j k,Nat.right_le_pair j k,?_⟩
  simp [direction]

def destination (x : Pos n) (j : ℕ) : Pos n :=
  let : Nonempty (Pos n) := ⟨x⟩
  denseSeq _ j

lemma dense (x : Pos n) : DenseRange (destination x) := by
  let : Nonempty (Pos n) := ⟨x⟩
  exact denseRange_denseSeq _

variable (x : Pos n)

def line (j : ℕ) (t : ℝ) := x.val + t • ((destination x j).val - x.val)

lemma inside (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line x j t ∈ positiveTimes n := by
  have h := E2.positive_convex n x.property (destination x j).property (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel 1 t)
  rwa [show line x j t = (1-t) • x.val + t • (destination x j).val by unfold line; module]

def length (j : ℕ) := 1 / (1 + ‖(destination x j).val - x.val‖)

lemma length_pos (j : ℕ) : 0 < length x j := by unfold length; positivity

def center (j k : ℕ) := line x j (length x j / k)

theorem positive (j k : ℕ) : center x j k ∈ positiveTimes n := by
  apply inside
  refine ⟨div_nonneg (length_pos x j).le (Nat.cast_nonneg _),?_⟩
  rcases k.eq_zero_or_pos with h|h
  · simp [h]
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h
  rw [one_mul]
  exact (div_le_self zero_le_one (le_add_of_nonneg_right (norm_nonneg _))).trans hk

theorem distance (j k : ℕ) : dist (center x j k) x.val ≤ 1/(k:ℝ) := by
  rw [center,line,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (div_nonneg (length_pos x j).le (Nat.cast_nonneg _)),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [length,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith

theorem converges (j : ℕ → ℕ) :
    Tendsto (fun k => center x (j k) k) atTop (𝓝 x.val) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => distance x (j k) k) (Decay.parameter 1))

lemma analytic_line (j : ℕ) (t : ℝ) : AnalyticAt ℝ (line x j) t :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

variable {x} {v : Events n → H} {a : ℕ → ℕ → H}

def Tracks (x : Pos n) (v : Events n → H) (a : ℕ → ℕ → H) :=
  ∀ j, Decay.Accurate (a j) (v ∘ line x j) (length x j)

lemma tracks (x : Pos n) (v : Events n → H) :
    Tracks x v (fun j k => v (center x j k)) :=
  fun j => Decay.Accurate.exact (v ∘ line x j) (length x j)

theorem on_lines (hv : AnalyticOnNhd ℝ v (positiveTimes n)) (x : Pos n) (j : ℕ) :
    AnalyticOnNhd ℝ (v ∘ line x j) (Icc (0:ℝ) 1) :=
  hv.comp (fun t _ => analytic_line x j t) (fun _ ht => inside x j ht)

end TensorOS.Scan
