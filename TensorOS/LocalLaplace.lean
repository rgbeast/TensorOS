module

public import TensorOS.LocalWindow
public import TensorOS.OrderedAnalyticity
public import TensorOS.LaplaceEquivalence

@[expose] public section

/-!
# A Fourier–Laplace estimate on one open set per word suffices

The Euclidean axioms still concern the whole hierarchy. Only the extra
continuity estimate is local. Real analyticity propagates the resulting
pairing, with no uniformity in the word or in the choice of window.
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

namespace Determining
variable (V : Determining n)

def estimate (L : ZeroTest n →L[ℂ] ℂ) :=
  ∃ P : Seminorm ℂ (RawTest n), Continuous P ∧
    ∀ f p, Represents f p → f ∈ V.space → ‖L f‖ ≤ P p

theorem extend {i : Fin n → Index r} (b : V.estimate (S i))
    (u : Normalized S) (e : E1 S) (k : E2 S) : ExtendsWord S i := by
  obtain ⟨P,hP,hb⟩ := b
  obtain ⟨W,hw,_⟩ := extend_on hP hb
  let T := positions ((factors i)⁻¹ • W)
  have hr (f p) (hp : Represents f p) (hv : f ∈ V.space) :
      S i f = factors i * relative T p := by
    unfold T
    rw [read_positions,_root_.smul_apply,smul_eq_mul,hw f p hp hv,
      mul_inv_cancel_left₀ (factors_ne i)]
  have hs : Forward.Supported (afterFirst n) T := by
    intro p _ hz
    have he := hr 0 p (zero _ (fun v hv => (hz v hv).eq_of_nhds)) V.space.zero_mem
    rw [map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (factors_ne i)
  have he : Forward.Represents (afterFirst n) (Forward.kernel (afterFirst n) T) T :=
    ⟨hs,hs.full_boundary,fun _ _ => rfl⟩
  refine ⟨_,AnalyticData.controlled_iff.mpr
    ⟨T,he,fun _ w => w.boundary.unique he.boundary⟩,?_⟩
  have hk : AnalyticOnNhd ℝ (fun x => factors i * Forward.kernel (afterFirst n) T (wick x))
      (chronological n) := fun x hx => analyticAt_const.mul (Window.kernel T x hx)
  have hd : EqOn (recovered S i) (fun x => factors i * Forward.kernel (afterFirst n) T (wick x))
      (chronological n) := by
    apply V.determine (k.real_analytic u e i) hk
    intro f hc ho hv
    rw [← (k.ordered u e).pairing i f hc ho,hr f _ (averaged_represents hc ho) hv,
      averaged_pair,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  intro f hc ho
  rw [(k.ordered u e).pairing i f hc ho]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : f.val x = 0
  · simp [hx]
  exact congrArg (· * f.val x) (hd (ho (subset_tsupport _ hx)))

end Determining
end Laplace

def LocalLaplace (S : Distributions r) :=
  ∀ {n : ℕ} (i : Fin n → Index r), ∃ V : Laplace.Window n, V.system.estimate (S i)

theorem local_laplace_iff (u : Normalized S) (e : E1 S) (k : E2 S) :
    LocalLaplace S ↔ LaplaceBound S := by
  constructor
  · intro h
    apply e.laplace_iff.mpr
    intro n i
    obtain ⟨V,hv⟩ := h i
    exact V.system.extend hv u e k
  · intro h n i
    obtain ⟨P,hP,he⟩ := h i
    exact ⟨Laplace.Window.whole n,P,hP,fun f p hp _ => he f p hp⟩

theorem local_correspondence : (Euclidean S ∧ LocalLaplace S) ↔
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B :=
  (and_congr_right (fun e : Euclidean S =>
    local_laplace_iff e.normalized e.invariance e.positive)).trans euclidean_iff

end TensorOS
