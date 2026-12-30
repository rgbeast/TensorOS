module

public import TensorOS.Reality
public import TensorWightman.SchwingerInjective

@[expose] public section

/-!
# The point Schwinger functions from TensorWightman

Use the actual components on Euclidean basis polarizations, including
the phase built into the TensorWightman Wick transformation. Compare
the two normalizations initially at positive ordered times.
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : WightmanAxioms B)

def four : Point ≃L[ℝ] Four := front.symm.trans Last.pos.symm

lemma four_apply (v : Point) : four v = (v 0,v 1,v 2,v 3) := rfl

lemma as_four (x : Events n) : Forward.asFour n x = four ∘ x := rfl

lemma four_injective (hx : Injective x) : Injective (Forward.asFour n x) :=
  four.injective.comp hx

def point (h : WightmanAxioms B) : Schwinger r :=
  fun {n} i x => h.schwinger (basis ∘ i) (Forward.asFour n x)

lemma polarized_cont (u : Fin n → Args r) :
    ContinuousOn (fun x => h.schwinger u (Forward.asFour n x)) (clear n) :=
  (h.analytic u).continuousOn.comp (Forward.asFour n).continuous.continuousOn
    (fun _ hx => four_injective hx)

theorem point_cont (i : Fin n → Index r) : ContinuousOn (point h i) (clear n) :=
  polarized_cont h (basis ∘ i)

theorem permute (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r) (x : Events n) :
    point h (i ∘ σ) (rearrange σ x) = point h i x :=
  h.permutation (basis ∘ i) σ (Forward.asFour n x)

lemma polarized_translate (u : Fin n → Args r) (v : Point) (hx : Injective x) :
    h.schwinger u (Forward.asFour n (move 1 v x)) = h.schwinger u (Forward.asFour n x) := by
  rw [move_one,map_add]
  exact h.translation u (four_injective hx) (four v)

theorem translate (v : Point) (i : Fin n → Index r) (hx : Injective x) :
    point h i (move 1 v x) = point h i x :=
  polarized_translate h (basis ∘ i) v hx

/-- TensorWightman's input labels include a Wick factor for every time index. -/
lemma laplace_basis (B : Kernels r) (i : Fin n → Index r) (y : Points n) :
    laplace B (basis ∘ i) y = factors i * B i (laplaceTest y) := by
  let T := ComponentData.extend (fun a : Fin n → Index r => B a)
  have he : T (TensorLabels.component ∘ i) = B i := extend_component _ _
  have hw : wickLabels (basis ∘ i) = fun k =>
      Wightman.Multiplet.phase (i k) • TensorLabels.component (i k) :=
    funext fun _ => wick_basis_component _
  rw [laplace,hw]
  change T (fun k => Wightman.Multiplet.phase (i k) • (TensorLabels.component ∘ i) k) _ = _
  rw [T.map_smul_univ,he,_root_.smul_apply,smul_eq_mul]
  rfl

theorem point_positive (hr : AnalyticData.Represents F B) (i : Fin n → Index r)
    (hx : x ∈ positiveTimes n) : point h i x = euclideanTrace F i x := by
  have hh := positiveTimes_iff.mp hx
  change h.fields.schwinger (basis ∘ i) _ = _
  rw [h.fields.schwinger_time (TensorExample.translations h.words) _ hh,h.reading,
    laplace_basis,euclideanTrace,wick_asFour,hr.wick_value i hh]

theorem ordered (hr : AnalyticData.Represents F B) (i : Fin n → Index r)
    (hx : x ∈ chronological n) : point h i x = euclideanTrace F i x := by
  let a := time (‖x‖+1)
  rw [← translate h a i (chronological_injective hx),point_positive h hr i (to_positive hx)]
  have he : wick (move 1 a x) = Forward.shift (wick x) (wickShift a) :=
    (shift_wick a x).symm
  apply congrArg (factors i * ·)
  refine ((hr i).agrees (wick_mem.mpr (to_positive hx).1)).trans
    (Eq.trans ?_ ((hr i).agrees (wick_mem.mpr hx)).symm)
  rw [he]
  exact Forward.kernel_shift (h.kinematics.invariant i) (h.tails i) (wick_mem.mpr hx) (wickShift a)

end Reverse

end TensorOS
