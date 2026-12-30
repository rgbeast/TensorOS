module

public import TensorOS.MatrixRecovery

@[expose] public section

/-!
# A countable family for the one-step and large-time gap tests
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}

namespace PacketGrid

theorem selected_countable [Countable Tag] : {a : Packet r | selected a}.Countable := by
  let (n : ℕ) : Countable (family n) := (countable n).to_subtype
  let f (a : Σ n, (Fin n → Index r) × (family n)) : Packet r := packetOf a.2.1 a.2.2.val
  refine (Set.countable_range f).mono ?_
  intro a ha
  exact ⟨⟨a.size,a.labels,⟨⟨a.test,a.support⟩,ha⟩⟩,rfl⟩

def later (hs : 0 ≤ s) (f : SupportedTest n) : SupportedTest n :=
  ⟨shiftTest (time s) f.val,shift_support (by rwa [time_time]) f.property⟩

theorem later_cont (hs : 0 ≤ s) : Continuous (later (n := n) hs) := by
  apply continuous_induced_rng.mpr
  exact (JointVacuum.translateTest (X := Events n) (fun _ => time s)).continuous.comp
    continuous_subtype_val

theorem reading_cont (e : E2 S) (hs : 0 ≤ s) (i : Fin n → Index r) :
    Continuous (fun f => (connected S s (packetOf i f) (packetOf i f)).re) := by
  have hv := e.vector_cont i
  have hl := hv.comp (later_cont hs)
  have hm : Continuous (fun f => ⟪e.omega,e.vector (packetOf i f)⟫_ℂ) :=
    continuous_const.inner hv
  have hc := (hv.inner (𝕜 := ℂ) hl).sub ((Complex.continuous_conj.comp hm).mul hm)
  apply (Complex.continuous_re.comp hc).congr
  intro f
  simp only [Function.comp_apply,e.gram,e.packet_mean,connected,gap_eq S _ _ hs]
  rfl

end PacketGrid

def GridGap (S : Distributions r) (s μ : ℝ) : Prop :=
  ∀ a : Packet r, PacketGrid.selected a →
    (connected S s a a).re ≤ Real.exp (-(s*μ)) * (connected S 0 a a).re

def GridTail (S : Distributions r) (s μ : ℝ) : Prop :=
  ∀ a : Packet r, PacketGrid.selected a → TailBound S s μ a

theorem gridGap_iff (e : E2 S) (hs : 0 < s) (μ : ℝ) :
    GridGap S s μ ↔ DiagonalBound S s μ := by
  refine ⟨fun h => PacketGrid.all_packets h ?_,fun h a _ => h a⟩
  intro n i
  exact isClosed_le (PacketGrid.reading_cont e hs.le i)
    (continuous_const.mul (PacketGrid.reading_cont e le_rfl i))

theorem gridTail_iff (u : Normalized S) (et : E1a S) (e : E2 S) (hs : 0 < s) (μ : ℝ) :
    GridTail S s μ ↔ GridGap S s μ :=
  ⟨fun h a ha => (h a ha).step u et e hs,
    fun h a _ => ((gridGap_iff e hs μ).mp h).tail et hs a⟩

end TensorOS
