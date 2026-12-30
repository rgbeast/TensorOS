module

public import TensorOS.LaplaceCriterion

@[expose] public section

/-!
# Every compact ordered transform has a Schwartz representative

The damped packet in relative momenta is a Schwartz function before
averaging. Its compactly supported average interchanges with every
tempered distribution.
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
open SchwartzIntegral

def packets (f : ZeroTest n) (x : Events n) : RawTest n :=
  f.val x • Residual.packet (carrier (afterFirst n)) (complexPhase n (wick x))

theorem summable (hc : HasCompactSupport ⇑f.val) (ho : tsupport ⇑f.val ⊆ chronological n) :
    SummableTests volume (packets f) := by
  have ha : Continuous (packets f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ chronological n
    · exact f.val.continuous.continuousAt.smul
        ((Residual.packet_cont (phase_interior (wick_mem.mpr hx))).comp
          (f := fun x => complexPhase n (wick x)) (x := x)
          ((complexPhase n).continuous.comp (wick_continuous n)).continuousAt)
    · refine (continuousAt_const (y := (0:RawTest n))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ho x) hx)] with y hy
      change f.val y = 0 at hy
      simp [packets,hy]
  have hk : HasCompactSupport (packets f) := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left _ _)
  exact ⟨ha,fun k j => ((sn_cont k j).comp ha).integrable_of_hasCompactSupport
    (hk.comp_left (g := sn k j) (map_zero _))⟩

def averaged (hc : HasCompactSupport ⇑f.val) (ho : tsupport ⇑f.val ⊆ chronological n) :=
  (summable hc ho).test

theorem averaged_represents (hc : HasCompactSupport ⇑f.val)
    (ho : tsupport ⇑f.val ⊆ chronological n) : Represents f (averaged hc ho) := by
  refine ⟨hc,ho,fun u hu => ?_⟩
  change (∫ x, packets f x u) = _
  apply integral_congr_ae
  filter_upwards with x
  change f.val x * Residual.packet _ _ u = _
  by_cases hx : f.val x = 0
  · rw [hx,zero_mul,zero_mul]
  have hz := wick_mem.mpr (ho (subset_tsupport _ hx))
  rw [(Residual.packet_near (phase_interior hz) hu).eq_of_nhds,exponent_eq]

theorem averaged_pair (hc : HasCompactSupport ⇑f.val)
    (ho : tsupport ⇑f.val ⊆ chronological n) (T : JointVacuum.Functional n) :
    relative T (averaged hc ho) =
      ∫ x, f.val x * Forward.kernel (afterFirst n) T (wick x) := by
  rw [averaged,SchwartzIntegral.interchange]
  apply integral_congr_ae
  filter_upwards with x
  rw [packets,map_smul,smul_eq_mul]
  rfl

end Laplace

end TensorOS
