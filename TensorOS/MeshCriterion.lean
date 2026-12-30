module

public import TensorOS.FiniteLevels

@[expose] public section

/-!
# The factorial condition as a sequence of finite tests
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

open RealDiagonal
namespace RealDiagonal.Mesh
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {P : ProbeFamily}
variable {cap : ℕ → ℕ}

lemma below_cap (hc : Tendsto cap atTop atTop)
    {f : ℕ → ℝ} {y : ℝ} (hf : Tendsto f atTop (𝓝 y)) :
    ∀ᶠ k in atTop, ⌊f k⌋₊ ≤ cap k := by
  obtain ⟨N,hN⟩ := exists_nat_gt y
  filter_upwards [hc.eventually (eventually_ge_atTop N),hf.eventually
    (ge_mem_nhds hN)] with k hk hl
  exact (Nat.floor_le_of_le hl).trans hk

lemma floor_bound {m C b : ℕ} {y w : ℝ} (hw : 1 ≤ w)
    (hf : ⌊y⌋₊ ≤ (C * ⌈w⌉₊ ^ b)^m) :
    (⌊y⌋₊:ℝ) ≤ (((C*2^b:ℕ):ℝ)+1) ^ m * (w^b)^m := by
  have hc : (⌈w⌉₊ : ℝ) ≤ 2*w :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ w)).le.trans (by linarith)
  have hp : 0 < w := by linarith
  push_cast
  rw [← mul_pow]
  calc
    _ ≤ ((C:ℝ) * (⌈w⌉₊:ℝ)^b)^m := by exact_mod_cast hf
    _ ≤ ((C:ℝ) * (2*w)^b)^m := by gcongr
    _ ≤ _ := by
      rw [mul_pow (2:ℝ), ← mul_assoc]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

/-- In a convergent sequence of readings the cap eventually has no effect.
There is no uniform threshold for its removal over the growing mesh. -/
theorem CofinalLevels.reflected (g : CofinalLevels P S cap) (hc : Tendsto cap atTop atTop)
    (u : Normalized S) (e : E1 S) (p : E2 S) : ReflectedGrowth S := by
  intro T ht
  obtain ⟨C,b,hb⟩ := g T ht
  obtain ⟨K,hK⟩ := absorb_error zero_le_one (C*2^b)
  refine ⟨K+1,b,by positivity,?_⟩
  intro n hn d hd hu i hi y hs
  let t : Target n := ⟨(y,d),hd,hu,hs⟩
  let F (k : ℕ) := readings P S i (approx t k) k
  have hl : Tendsto F atTop (𝓝 (diagonal (recovered S) i t)) :=
    reading_limit t P (p.ordered u e) i
  have hw := ((continuous_budget n).tendsto t).comp (approx_limit t)
  apply le_of_tendsto_of_tendsto_of_frequently hl
    ((tendsto_const_nhds (x := (K:ℝ)+1) |>.mul (hw.pow b)).pow (n+n))
  refine (hb.and_eventually ((eventually_ge_atTop n).and
    ((approx_mem t).and (below_cap hc hl)))).mono ?_
  rintro k ⟨hp,hk,hm,hf⟩
  have ha : ⌊F k⌋₊ ≤ (C * ⌈budget (approx t k)⌉₊ ^ b)^(n+n) := by
    have ha' := hp ⟨n,i,approx t k⟩ ⟨⟨hn,hk.trans (Nat.le_succ k)⟩,hi,hm⟩
    change min ⌊F k⌋₊ (cap k) ≤ _ at ha'
    rwa [min_eq_left hf] at ha'
  have hpos : 0 ≤ F k := norm_nonneg _
  have hwk := one_le_budget (approx t k) hn
  apply hK (by omega) (one_le_pow₀ hwk) (y := (⌊F k⌋₊:ℝ))
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hpos))]
    linarith [Nat.lt_floor_add_one (F k)]
  · rw [mul_pow]
    exact floor_bound hwk ha

end RealDiagonal.Mesh

open RealDiagonal.Mesh
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {cap : ℕ → ℕ}

theorem cofinal_levels_iff (h : Basic S) (P : ProbeFamily) (hc : Tendsto cap atTop atTop) :
    CofinalLevels P S cap ↔ OriginalGrowth S :=
  ⟨fun g => (reflected_original_iff h).mp
    (g.reflected hc h.normalized h.invariance h.positive),
   fun g => (all_of_packet_bound ((local_packet_growth_iff h).mpr g) P cap).cofinal⟩

theorem all_levels_iff (h : Basic S) (P : ProbeFamily) (hc : Tendsto cap atTop atTop) :
    AllLevels P S cap ↔ OriginalGrowth S :=
  ⟨fun g => (cofinal_levels_iff h P hc).mp g.cofinal,
   fun g => all_of_packet_bound ((local_packet_growth_iff h).mpr g) P cap⟩

/-- One explicit natural mesh, normalized bump family and cap `k`. -/
theorem tensor_os_levels (e : Euclidean S)
    (g : CofinalLevels ProbeFamily.standard S id) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_original e ((cofinal_levels_iff e.basic _ tendsto_id).mp g)

end TensorOS
