module

public import TensorOS.FixedProbes

@[expose] public section

/-!
# OS II growth at all scales and on sparse subsequences

Each protocol is fixed before the hierarchy. The estimates on a
countable grid use neither derivatives nor complex extrapolation.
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

open MeasureTheory RealDiagonal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {P : ProbeFamily}

/-- One real observation for each component word, real target and scale.
Only grid entries are used in the two growth tests below. -/
abbrev Readings (r : Tag → ℕ) :=
  ∀ {n : ℕ}, (Fin n → Index r) → Target n → ℕ → ℝ

def readings (P : ProbeFamily) (S : Distributions r) : Readings r :=
  fun i t k => ‖S (joined i i) (P.test t k)‖

/-- A common bound at every scale, with no threshold for the index. -/
def UniformReadings (Y : Readings r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C b : ℕ), ∀ {n : ℕ}, 0 < n →
    ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
    ∀ t ∈ grid n, ∀ k, Y i t k ≤ (((C:ℝ)+1) * budget t ^ b)^(n+n)

/-- A common bound at infinitely many resolutions at each target.
The subsequence may depend on the word and the target. -/
def FrequentReadings (Y : Readings r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C b : ℕ), ∀ {n : ℕ}, 0 < n →
    ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
    ∀ t ∈ grid n, ∃ᶠ k in atTop, Y i t k ≤ (((C:ℝ)+1) * budget t ^ b)^(n+n)

theorem LocalPacketGrowth.uniform (g : LocalPacketGrowth S) (P : ProbeFamily) :
    UniformReadings (readings P S) := by
  intro T ht
  obtain ⟨D,b,hD,h⟩ := g T ht
  obtain ⟨C,hc⟩ := exists_nat_gt D
  refine ⟨C,b,?_⟩
  intro n hn i hi t _ k
  have hu := h hn i hi t (P.localTest t k) (P.near t k)
  have he : (∫ y, ‖(P.localTest t k).f y‖) = 1 := (P.normalized t k).mass
  rw [he,one_pow,mul_one] at hu
  apply hu.trans
  have hp := budget_pos t hn
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hc.trans (lt_add_one _)).le (by positivity)) _

theorem UniformReadings.frequent {Y : Readings r} (u : UniformReadings Y) :
    FrequentReadings Y := by
  intro T ht
  obtain ⟨C,b,h⟩ := u T ht
  exact ⟨C,b,fun hn i hi t he => (Eventually.of_forall (h hn i hi t he)).frequently⟩

theorem FrequentReadings.diagonal (h : FrequentReadings (readings P S))
    (u : Normalized S) (e : E1 S) (p : E2 S) : DiagonalGrowth S := by
  intro T ht
  obtain ⟨C,b,hb⟩ := h T ht
  refine ⟨C+1,b,?_⟩
  intro n hn i hi t ht
  have ho := p.ordered u e
  have hd := le_of_tendsto_of_frequently (P.limit ho i t) (hb hn i hi t ht)
  have hp := budget_pos t hn
  refine (RealDiagonal.limit ho i t).eventually (ge_mem_nhds ?_)
  apply hd.trans_lt
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right
    (by push_cast; linarith) (pow_pos hp _)) (by positivity) (by omega)

/-- The same estimate works for arbitrary complex compact packets,
with only the L¹ cost, and can be tested on any one admissible family. -/
theorem local_packet_growth_iff (h : Basic S) :
    LocalPacketGrowth S ↔ OriginalGrowth S :=
  ⟨fun g => (diagonal_original_iff h).mp
    ((g.uniform ProbeFamily.standard).frequent.diagonal h.normalized h.invariance h.positive),
    fun g => ((reflected_original_iff h).mpr g).packets h.normalized h.invariance h.positive⟩

theorem uniform_readings_iff (h : Basic S) (P : ProbeFamily) :
    UniformReadings (readings P S) ↔ OriginalGrowth S :=
  ⟨fun g => (diagonal_original_iff h).mp
    (g.frequent.diagonal h.normalized h.invariance h.positive),
    fun g => ((local_packet_growth_iff h).mpr g).uniform P⟩

theorem frequent_readings_iff (h : Basic S) (P : ProbeFamily) :
    FrequentReadings (readings P S) ↔ OriginalGrowth S :=
  ⟨fun g => (diagonal_original_iff h).mp
    (g.diagonal h.normalized h.invariance h.positive),
    fun g => ((uniform_readings_iff h P).mpr g).frequent⟩

end TensorOS
