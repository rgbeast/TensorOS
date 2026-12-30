module

public import TensorOS.LaplaceNecessity
public import TensorOS.LaplaceExtension

@[expose] public section

/-!
# The Euclidean transform criterion supplies the full forward-tube boundary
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
open JointVacuum (toMomentum toPosition momentum_position)
open Wightman.System (flip)

/-- Return to the positions and Fourier convention of the mixed Wightman hierarchy. -/
def positions (W : Dist n) : JointVacuum.Functional n :=
  W.comp ((flip n).comp ((Lists.push n).comp (toMomentum n).toContinuousLinearMap))

lemma read_positions (W : Dist n) (p : RawTest n) : relative (positions W) p = W p := by
  rw [JointVacuum.relative_apply]
  change W (flip n (Lists.push n (toMomentum n (toPosition n _)))) = W p
  rw [momentum_position,Lists.push_pull,Wightman.System.flip_flip]

def Pairing (S : Distributions r) (i : Fin n → Index r) (T : JointVacuum.Functional n) :=
  ∀ f p, Represents f p → S i f = factors i * relative T p

theorem Pairing.spectrum {i : Fin n → Index r} (h : Pairing S i T) :
    Forward.Supported (afterFirst n) T := by
  intro p _ hz
  have he := h 0 p (zero _ (fun u hu => (hz u hu).eq_of_nhds))
  rw [map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (factors_ne i)

theorem Pairing.ordered {i : Fin n → Index r} (h : Pairing S i T)
    (hc : HasCompactSupport ⇑f.val) (ho : tsupport ⇑f.val ⊆ chronological n) :
    S i f = ∫ x, (factors i * Forward.kernel (afterFirst n) T (wick x)) * f.val x := by
  rw [h f _ (averaged_represents hc ho),averaged_pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

end Laplace

theorem LaplaceBound.pairing (h : LaplaceBound S) (i : Fin n → Index r) :
    ∃ T : JointVacuum.Functional n, Laplace.Pairing S i T := by
  obtain ⟨P,hP,he⟩ := h i
  obtain ⟨W,hw⟩ := Laplace.Bound.extend (show Laplace.Bound (S i) P from ⟨hP,he⟩)
  refine ⟨Laplace.positions ((factors i)⁻¹ • W),fun f p hp => ?_⟩
  rw [Laplace.read_positions,_root_.smul_apply,smul_eq_mul,hw f p hp,
    mul_inv_cancel_left₀ (factors_ne i)]

theorem LaplaceBound.extension (h : LaplaceBound S) : Extends S := by
  intro n i
  obtain ⟨T,hT⟩ := h.pairing i
  have he : Forward.Represents (afterFirst n) (Forward.kernel (afterFirst n) T) T :=
    ⟨hT.spectrum,hT.spectrum.full_boundary,fun _ _ => rfl⟩
  exact ⟨_,AnalyticData.controlled_iff.mpr
    ⟨T,he,fun _ k => k.boundary.unique he.boundary⟩,fun _ hc ho => hT.ordered hc ho⟩

end TensorOS
