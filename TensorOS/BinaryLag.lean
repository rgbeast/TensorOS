module

public import TensorOS.ScanReadings
public import TensorOS.EnergyThreshold

@[expose] public section

/-!
# One binary comparison per lag for a countable collection of fields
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

open scoped ENNReal
open ComponentData (Kernels WightmanAxioms)
variable {B : Kernels r} {s : ℝ}

abbrev Task (r : Tag → ℕ) := ℚ × (Σ n : ℕ, Fin n → Index r)

structure Schedule (r : Tag → ℕ) where
  task : ℕ → Task r
  often : ∀ t j, ∃ᶠ k in atTop, task k = t ∧ direction k = j

def Schedule.ofCountable (r : Tag → ℕ) [Countable Tag] : Schedule r := by
  let : Nonempty (Task r) := ⟨0,0,Fin.elim0⟩
  let f := (exists_surjective_nat (Task r)).choose
  have hf : Surjective f := (exists_surjective_nat (Task r)).choose_spec
  refine ⟨fun k => f (Nat.unpair (Nat.unpair k).2).1,fun t j => ?_⟩
  obtain ⟨l,rfl⟩ := hf t
  refine frequently_atTop.2 fun m => ⟨Nat.pair j (Nat.pair l m),
    (Nat.right_le_pair l m).trans (Nat.right_le_pair j _),?_⟩
  simp [direction]

namespace Schedule
variable (u : Schedule r)

def valueAt (t : Task r) (D : Readings r) (s : ℝ) (k : ℕ) :=
  D t.2.1 t.2.2 k (k*s)

def threshold (s : ℝ) (q : ℚ) (k : ℕ) := Real.exp (-(s*q))^k

lemma threshold_pos (s : ℝ) (q : ℚ) (k : ℕ) : 0 < threshold s q k :=
  pow_pos (Real.exp_pos _) _

/-- The comparison in a band of width twice the reference exponential is
arbitrary. The reader never needs the real value of the centered entry. -/
def Reliable (D : Readings r) (s : ℝ) (bits : ℕ → Bool) :=
  ∀ k : ℕ,
    (valueAt (u.task k) D s k ≤ k * threshold s (u.task k).1 k → bits k = true) ∧
    (bits k = true → valueAt (u.task k) D s k ≤ ((k:ℝ)+2) * threshold s (u.task k).1 k)

open scoped Classical in
def compareAt (s : ℝ) (v : ℕ → ℝ) (k : ℕ) : Bool :=
  decide (v k ≤ ((k:ℝ)+1) * threshold s (u.task k).1 k)

def encode (s : ℝ) (D : Readings r) : ℕ → Bool :=
  u.compareAt s fun k => valueAt (u.task k) D s k

theorem reliable_of_error {D : Readings r} {v : ℕ → ℝ}
    (he : ∀ k, |v k - valueAt (u.task k) D s k| ≤ threshold s (u.task k).1 k) :
    u.Reliable D s (u.compareAt s v) := by
  intro k
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he k)
  simp only [compareAt,decide_eq_true_eq]
  constructor <;> intro h <;> linarith

theorem reliable (s : ℝ) (D : Readings r) : u.Reliable D s (u.encode s D) := by
  apply u.reliable_of_error
  intro k
  rw [sub_self,abs_zero]
  exact (threshold_pos _ _ _).le

def Pass (bits : ℕ → Bool) (q : ℚ) :=
  ∀ (n : ℕ) (i : Fin n → Index r) (j : ℕ), ∃ᶠ k in atTop,
    u.task k = (q,⟨n,i⟩) ∧ direction k = j ∧ bits k = true

variable {u} {D : Readings r} {bits : ℕ → Bool} {q : ℚ}
variable {e : E2 S} {et : E1a S} {X : Centers}

theorem Reliable.pass (h : u.Reliable D s bits) (o : Observes e et X D)
    (hs : 0 < s) (g : e.Suppression et s q) : u.Pass bits q := by
  intro n i j
  refine ((u.often (q,⟨n,i⟩) j).and_eventually (o.linear hs g n i)).mono ?_
  rintro k ⟨⟨hk,hj⟩,hg⟩
  refine ⟨hk,hj,(h k).1 ?_⟩
  rw [hk]
  exact hg

theorem Reliable.returns (h : u.Reliable D s bits) (g : u.Pass bits q) :
    Returns D s (Real.exp (-(s*q))) := by
  intro n i j b hb
  refine ((g n i j).and_eventually
    ((Decay.geometric (Real.exp_pos _) hb 3 1).and (eventually_ge_atTop 1))).mono ?_
  rintro k ⟨⟨ht,hj,hk⟩,hu,hk'⟩
  have hh := (h k).2 hk
  rw [ht] at hh
  rw [pow_one] at hu
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk'
  exact ⟨hj,hh.trans ((mul_le_mul_of_nonneg_right (show (k:ℝ)+2 ≤ 3*k by linarith)
    (threshold_pos s q k).le).trans hu)⟩

theorem Reliable.gap_iff (h : u.Reliable D s bits) (o : Observes e et X D)
    (hd : OrderedDensity S A) (hn : Normalized S) (p : E1 S) (hs : 0 < s) (q : ℚ) :
    u.Pass bits q ↔ GridGap S s q :=
  ⟨fun g => (o.returns_iff hd hn p hs q).mpr (h.returns g),
    fun g => h.pass o hs ((e.packet_step_iff et hn hs).mpr g)⟩

end Schedule

end TensorOS.Scan
