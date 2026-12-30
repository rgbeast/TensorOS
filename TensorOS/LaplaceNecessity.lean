module

public import TensorOS.LaplaceTest
public import TensorOS.ChartBounds

@[expose] public section

/-!
# The spectral cone controls the real Euclidean transform

The first variable of the relative momentum is pinned by translation
invariance. Pointwise vanishing on the remaining *closed* cone suffices
by density of its interior and temperedness.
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
open MeasureTheory
open JointVacuum (relative TailSupport ShiftInvariant)
open Forward (carrier complexPhase phase_interior)
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {S : Distributions r}
namespace Laplace
variable {f g : ZeroTest n} {p q : RawTest n} {T : JointVacuum.Functional n}
open Wightman.System (lower flip reset reset_causal pin_apply)
open JointVacuum (successive)

theorem annihilate (hs : ShiftInvariant T) (ht : TailSupport T)
    (hz : ∀ u ∈ carrier (afterFirst n), p u = 0) : relative T p = 0 := by
  have he (u : Points n) (hu : u ∈ causal n) : flip n p (reset u) = 0 :=
    hz (lower n (reset u)) ⟨fun i => Corr.down_future (reset_causal hu i) 0,Forward.zero_reset u⟩
  change successive T (flip n p) = 0
  cases n with
  | zero => exact ht.unlowered.pointwise (causal_dense_interior _) he
  | succ n =>
    rw [hs.pin]
    apply ht.unlowered.pointwise (causal_dense_interior _)
    intro u hu
    rw [pin_apply]
    exact mul_eq_zero_of_right _ (he u hu)

theorem read (hs : ShiftInvariant T) (ht : TailSupport T) (h : Represents f p) :
    relative T p = ∫ x, f.val x * Forward.kernel (afterFirst n) T (wick x) := by
  rw [← averaged_pair h.compact h.ordered,← sub_eq_zero,← map_sub]
  apply annihilate hs ht
  intro u hu
  change p u - averaged h.compact h.ordered u = 0
  rw [h.agrees u hu,(averaged_represents h.compact h.ordered).agrees u hu,sub_self]

end Laplace

lemma Boundary.laplace_pair (hb : Boundary S B) (i : Fin n → Index r)
    (hs : ShiftInvariant (B i)) {f : ZeroTest n} {p : RawTest n} (hp : Laplace.Represents f p) :
    S i f = factors i * relative (B i) p := by
  obtain ⟨F,hF,h⟩ := hb
  rw [hF i f hp.compact hp.ordered,Laplace.read hs (h.spectrum i).tails hp,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val x = 0
  · simp [hx]
  have he : F i (wick x) = Forward.kernel (afterFirst n) (B i) (wick x) :=
    (h i).agrees (wick_mem.mpr (hp.ordered (subset_tsupport _ hx)))
  rw [euclideanTrace,he]
  ring

theorem Boundary.laplace (hb : Boundary S B) (e : E1 S) : LaplaceBound S := by
  intro n i
  let M := relative (B i)
  refine ⟨(normSeminorm ℂ ℂ).comp M.toLinearMap,M.continuous.norm,fun f p hp => ?_⟩
  have hs : ShiftInvariant (B i) := by
    obtain ⟨F,hF,h⟩ := hb
    exact (e.boundary hF h _).invariant i
  rw [hb.laplace_pair i hs hp,norm_mul,Separated.factors_norm,one_mul]
  exact le_rfl

end TensorOS
