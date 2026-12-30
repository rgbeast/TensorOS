module

public import TensorOS.ArcDetermination
public import TensorOS.PointSpectrum

@[expose] public section

/-!
# A single centered reading at each lag and component word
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

variable {s μ d : ℝ} {X : Centers}

def standard : Centers := fun n =>
  ⟨fun i => time ((i.val:ℝ)+1),fun i j hij => by
    change time _ 0 < time _ 0
    simp only [time_time]
    exact add_lt_add_left (Nat.cast_lt.mpr hij) _,fun i => by simp only [time_time]; positivity⟩

abbrev Readings (r : Tag → ℕ) :=
  ∀ n : ℕ, (Fin n → Index r) → ℕ → ℝ → ℝ

/-- For each word and each relaxed rate, all sufficiently late readings pass. -/
def Upper (D : Readings r) (s d : ℝ) :=
  ∀ n i, ∀ b : ℝ, d < b → ∀ᶠ k : ℕ in atTop, D n i k (k*s) ≤ b^k

/-- An arbitrary infinite set of passes per direction and per relaxed rate. -/
def Returns (D : Readings r) (s d : ℝ) :=
  ∀ n i, ∀ j : ℕ, ∀ b : ℝ, d < b →
    ∃ᶠ k : ℕ in atTop, direction k = j ∧ D n i k (k*s) ≤ b^k

theorem Upper.returns {D : Readings r} (h : Upper D s d) : Returns D s d :=
  fun n i j b hb => (Scan.returns j).and_eventually (h n i b hb)

variable (e : E2 S) (et : E1a S) {D : Readings r}

/-- A realization that tracks each ray to all orders, with common limit
when the rays are interleaved. The reading at index `k` uses a single
configuration and its translate. -/
def Observes (X : Centers) (D : Readings r) : Prop :=
  ∀ n i, ∃ a : ℕ → ℕ → e.Space, Tracks (X n) (e.point i) a ∧
    Tendsto (fun k => a (direction k) k) atTop (𝓝 (e.point i (X n).val)) ∧
    ∀ k t, 0 ≤ t → ‖e.residual et (t/2) (a (direction k) k)‖^2 = D n i k t

def evolution (s : ℝ) (k : ℕ) := e.residual et (k*s/2)

lemma laws (hs : 0 < s) : Decay.Laws (evolution e et s) where
  decreasing v j k h := pow_le_pow_left₀ (norm_nonneg _) (e.residual_le et
    (s := j*s/2) (t := k*s/2) (by positivity) (by gcongr) v) _
  convex v k := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (evolution e et s k v) (evolution e et s (k+2) v)
    unfold evolution at *
    rw [← e.balance et hs.le v v k,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) h 2

variable {e et}

lemma Observes.linear (h : Observes e et X D) (hs : 0 < s)
    (g : e.Suppression et s μ) (n : ℕ) (i : Fin n → Index r) :
    ∀ᶠ k : ℕ in atTop, D n i k (k*s) ≤ k * Real.exp (-(s*μ))^k := by
  obtain ⟨a,_,ht,he⟩ := h n i
  let R := evolution e et s
  have hc : ∀ᶠ k : ℕ in atTop,
      ‖R 0 (a (direction k) k)‖^2 ≤ ‖R 0 (e.point i (X n).val)‖^2+1 :=
    ((((R 0).continuous.tendsto _).comp ht).norm.pow 2).eventually (ge_mem_nhds (lt_add_one _))
  have hd (v : e.Space) : Decay.Steps R (Real.exp (-(s*μ))) v := by
    intro k
    have hk : 0 ≤ (k:ℝ)*s/2 := by positivity
    have hh := g (e.heat et (k*s/2) v)
    rw [e.residual_heat et (half_pos hs).le hk,e.residual_heat et le_rfl hk,
      zero_add,show s/2+k*s/2 = ((k+1:ℕ):ℝ)*s/2 by push_cast; ring] at hh
    exact hh
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (‖R 0 (e.point i (X n).val)‖^2+1))] with k hk hg
  rw [← he _ _ (by positivity),mul_comm (k:ℝ) (Real.exp _ ^ k)]
  exact ((hd (a (direction k) k)).bound (Real.exp_pos _) k).trans
    (mul_le_mul_of_nonneg_left (hk.trans hg) (by positivity))

lemma Observes.upper (h : Observes e et X D) (hs : 0 < s)
    (g : e.Suppression et s μ) : Upper D s (Real.exp (-(s*μ))) := by
  intro n i b hb
  filter_upwards [h.linear hs g n i,Decay.geometric (Real.exp_pos _) hb 1 1] with k hk hg
  rw [one_mul,pow_one] at hg
  exact hk.trans hg

theorem Observes.suppression (h : Observes e et X D) (hd : OrderedDensity S A) (p : E1 S)
    (hs : 0 < s) (g : Returns D s (Real.exp (-(s*μ)))) : e.Suppression et s μ := by
  rw [e.total_step_iff et (e.state_total hd) hs
    (fun a k => ⟨_,e.heat_state et hd a (by positivity)⟩)]
  intro w
  obtain ⟨a,ha,_,he⟩ := h w.size w.labels
  have hr (j : ℕ) : Decay.Rate (evolution e et s) (Real.exp (-(s*μ))) (a j) := by
    intro b hb
    refine (g w.size w.labels j b hb).mono ?_
    rintro k ⟨hk,hb⟩
    change ‖e.residual et (k*s/2) (a j k)‖^2 ≤ _
    rw [← hk,he _ _ (by positivity)]
    exact hb
  have hl := ha.steps (e.point_analytic hd p w.labels) (laws e et hs)
    (Real.exp_pos _) hr w.config w.positive 0
  simpa only [e.point_eq _ w.positive,evolution,Nat.zero_add,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,
    zero_div] using! hl

theorem Observes.gap_iff (h : Observes e et X D) (hd : OrderedDensity S A)
    (u : Normalized S) (p : E1 S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ Upper D s (Real.exp (-(s*μ))) :=
  (e.packet_step_iff et u hs).symm.trans
    ⟨h.upper hs,fun g => h.suppression hd p hs g.returns⟩

theorem Observes.returns_iff (h : Observes e et X D) (hd : OrderedDensity S A)
    (u : Normalized S) (p : E1 S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ Returns D s (Real.exp (-(s*μ))) :=
  (e.packet_step_iff et u hs).symm.trans
    ⟨fun g => (h.upper hs g).returns,h.suppression hd p hs⟩

end TensorOS.Scan
