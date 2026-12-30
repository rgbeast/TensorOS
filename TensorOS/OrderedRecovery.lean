module

public import TensorOS.FiniteOrders

@[expose] public section

/-!
# Continuous ordered Schwinger functions from Euclidean distributions

E0, E1, E2 and normalization give a density at each arity. Only the
quantitative estimate on its value uses a prescribed rate in the arity.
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
open MeasureTheory Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {T : Set Tag} {p : ℕ} {x : Events n} {i : Fin n → Index r}

/-- The constants may vary with the finite collection of field species.
They are uniform in all arities and polarizations within that collection. -/
def OSGrowth (S : Distributions r) := ∀ T : Set Tag, T.Finite →
  ∃ s α β γ, LinearGrowth S (components r T) s α β γ

def recovered (S : Distributions r) : Schwinger r :=
  fun {n} i => if n = 0 then fun _ => 1 else density (extension (S i))

theorem WindowGrowth.point_bound (g : WindowGrowth S (components r T) (2*n) s α β γ)
    (unit : Normalized S) (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p)
    (hn : 0 < n) (hx : Patch x w R) (hi : ∀ j, i j ∈ components r T) :
    ‖recovered S i x‖ ≤ (coefficient α β γ w R s p n * π^4)^n := by
  obtain ⟨a,ha,hb⟩ := local_mask g unit et e hp hn hx hi
  rw [recovered,ite_eq_right hn.ne',a.evaluation hx.positive (show a.χ x ≠ 0 by simp [ha]),
    ha,div_one]
  exact hb

lemma E2.covered (e : E2 S) (unit : Normalized S) (et : E1 S)
    (hn : 0 < n) (i : Fin n → Index r) : Covered (extension (S i)) := by
  let T := Set.range fun j => (i j).1
  have ht : T.Finite := Set.finite_range _
  have hi : ∀ j, i j ∈ components r T := fun j => Set.mem_range_self j
  obtain ⟨p,hp⟩ := (ht.image r).bddAbove
  obtain ⟨s,α,hg⟩ := finite_window S (components.finite r ht) (2*n)
  intro x hx
  obtain ⟨w,R,hx⟩ := exists_patch hx
  obtain ⟨a,ha,_⟩ := local_mask hg unit et e (p := p)
    (fun t h => hp (mem_image_of_mem r h)) hn hx hi
  exact ⟨a,ha.trans_ne one_ne_zero⟩

theorem E2.ordered (e : E2 S) (unit : Normalized S) (et : E1 S) :
    OrderedDensity S (recovered S) where
  continuous := by
    intro n i
    obtain rfl|hn := Nat.eq_zero_or_pos n
    · simp only [recovered,ite_true]; exact continuousOn_const
    rw [recovered,ite_eq_right hn.ne']
    exact (e.covered unit et hn i).continuous
  pairing := by
    intro n i f hf hs
    obtain rfl|hn := Nat.eq_zero_or_pos n
    · simp only [recovered,ite_true,one_mul,unit i f,Measure.volume_pi_eq_dirac
        (x := (0 : Events 0)),integral_dirac]
    rw [recovered,ite_eq_right hn.ne',← extension_apply (S i) f]
    exact (e.covered unit et hn i).pairing _ hf hs

theorem E2.exists_ordered (e : E2 S) (unit : Normalized S) (et : E1 S) :
    ∃ A, OrderedDensity S A := ⟨_,e.ordered unit et⟩

end TensorOS
