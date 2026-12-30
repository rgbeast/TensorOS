module

public import TensorOS.SparseUniqueness
public import TensorOS.CountableLaplace
public import TensorOS.FiniteTruncations
public import TensorOS.FullDensity

@[expose] public section

/-!
# Reconstruction and inversion using one germ per order

Only the additional Laplace estimates use the sparse family here. The linear
combinations and associated Schwartz costs are fixed before seeing any theory.
Each chosen representative is tested together with its actual Euclidean probe.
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

namespace Germ
open JointVacuum (JointTest)
variable (x : ∀ n, Chamber n) (K : ℕ → ℕ → ℕ)

def budget (S : Distributions r) : Prop :=
  CheckLaplace (fun n => system (x n) (K n)) S

theorem correspondence : (Euclidean S ∧ budget x K S) ↔
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  checked_correspondence _

variable (a : Chamber n) (k : ℕ → ℕ)

theorem combinations (j : ℕ) :
    (system a k).probe j ∈ Submodule.span ℂ (family a k) :=
  (system a k).probe_mem j

theorem inversion (b : FullBoundary S B) (h : WightmanAxioms B) (i : Fin n → Index r)
    (F : JointTest n) :
    ∃ f : ℕ → ZeroTest n, (∀ m, f m ∈ Submodule.span ℂ (family a k)) ∧
      Tendsto (fun m => (factors i)⁻¹ * S i (f m)) atTop (𝓝 (B i F)) := by
  refine ⟨(system a k).inverseTest F,fun _ => combinations _ _ _,?_⟩
  exact b.ordered.inversion_on _ i (h.kinematics.invariant i) F

variable {R : Distributions r}

def closeReadings (L M : ZeroTest n →L[ℂ] ℂ) : Prop :=
  ∀ j, ∃ᶠ k in atTop, ‖L (test a j k) - M (test a j k)‖ ≤ step a j k ^ (k+1)

theorem readings_iff (u : Basic S) (v : Basic R) (i : Fin n → Index r) :
    closeReadings a (S i) (R i) ↔ S i = R i := by
  constructor
  · intro d
    have hs := E2.full_density u.positive u.normalized u.invariance u.symmetry
    have hr := E2.full_density v.positive v.normalized v.invariance v.symmetry
    have ha := hs.analytic i
    have hb := hr.analytic i
    have ho : chronological n ⊆ Separated.clear n := fun _ h => chronological_injective h
    have he : EqOn (densityOf S i) (densityOf R i) (Separated.clear n) := by
      apply Separated.analytic_ordered ha hb
      apply determine_of_close a (ha.mono ho) (hb.mono ho)
      intro j
      refine (d j).mono fun k hk => ?_
      rwa [← hs.pair,← hr.pair]
    apply ContinuousLinearMap.ext
    intro f
    rw [hs.pair,hr.pair,Reverse.flat_congr he f]
  · intro h j
    apply Eventually.frequently
    filter_upwards with k
    rw [h,sub_self,norm_zero]
    exact pow_nonneg (pos a j k).le _

end Germ
end Laplace

end TensorOS
