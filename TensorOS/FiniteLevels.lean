module

public import TensorOS.MeshLimits

@[expose] public section

/-!
# A finite array of bounded integers at each mesh level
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

namespace RealDiagonal.Mesh
variable {Tag : Type} {r : Tag → ℕ} {T : Set Tag} {S : Distributions r}
variable {P : ProbeFamily} {cap : ℕ → ℕ}

/-- An entry records the length, the polarized word and a grid point. -/
abbrev Entry (r : Tag → ℕ) := Σ n, (Fin n → Index r) × Target n

def entries (r : Tag → ℕ) (T : Set Tag) (k : ℕ) : Set (Entry r) :=
  (Icc 1 (k+1)).sigma fun n =>
    {i : Fin n → Index r | ∀ j, i j ∈ components r T} ×ˢ level k n

theorem entries_finite (r : Tag → ℕ) (hT : T.Finite) (k : ℕ) :
    (entries r T k).Finite :=
  (finite_Icc _ _).sigma fun n _ =>
    (Set.Finite.pi' fun _ => components.finite r hT).prod (level_finite k n)

/-- Saturation at a prescribed cap makes the alphabet finite at each level. -/
def digit (P : ProbeFamily) (S : Distributions r) (cap : ℕ → ℕ) (k : ℕ)
    (e : Entry r) : Fin (cap k + 1) :=
  ⟨min ⌊readings P S e.2.1 e.2.2 k⌋₊ (cap k), Nat.lt_succ_of_le (min_le_right _ _)⟩

def threshold (C b : ℕ) (e : Entry r) :=
  (C * ⌈budget e.2.2⌉₊ ^ b) ^ (e.1 + e.1)

def Pass (P : ProbeFamily) (S : Distributions r) (cap : ℕ → ℕ)
    (T : Set Tag) (C b k : ℕ) :=
  ∀ e ∈ entries r T k, (digit P S cap k e).val ≤ threshold C b e

/-- Constants are common to all levels and lengths on the finite alphabet. -/
def AllLevels (P : ProbeFamily) (S : Distributions r) (cap : ℕ → ℕ) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ C b, ∀ k, Pass P S cap T C b k

/-- An unbounded set of good levels suffices. -/
def CofinalLevels (P : ProbeFamily) (S : Distributions r) (cap : ℕ → ℕ) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ C b, ∃ᶠ k in atTop, Pass P S cap T C b k

theorem AllLevels.cofinal (h : AllLevels P S cap) : CofinalLevels P S cap := by
  intro T ht
  obtain ⟨C,b,hb⟩ := h T ht
  exact ⟨C,b,(Eventually.of_forall hb).frequently⟩

theorem all_of_packet_bound (g : LocalPacketGrowth S) (P : ProbeFamily) (cap : ℕ → ℕ) :
    AllLevels P S cap := by
  intro T ht
  obtain ⟨D,b,hD,h⟩ := g T ht
  obtain ⟨C,hc⟩ := exists_nat_gt D
  refine ⟨C,b,?_⟩
  rintro k ⟨n,i,t⟩ ⟨⟨hn,_⟩,hi,_⟩
  refine (min_le_left _ _).trans (Nat.floor_le_of_le (a := readings P S i t k) ?_)
  have hu := h hn i hi t (P.localTest t k) (P.near t k)
  rw [show (∫ y, ‖(P.localTest t k).f y‖) = 1 from (P.normalized t k).mass, one_pow,
    mul_one] at hu
  apply hu.trans
  have hp := budget_pos t hn
  change _ ≤ (((C * ⌈budget t⌉₊ ^ b) ^ (n+n) : ℕ) : ℝ)
  push_cast
  have := Nat.le_ceil (budget t)
  gcongr

end RealDiagonal.Mesh
end TensorOS
