module

public import TensorOS.SchwingerIdentity

@[expose] public section

/-!
# Finite tensor contractions on the complete Euclidean configuration space

On the dense set of configurations with distinct times all polarizations
are evaluated by one multilinear functional, after sorting and a common
translation. Continuity then removes the ordering restriction.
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
open TensorLabels (Space component)
open Wightman.Multiplet (wick_weight phase)

def polarize (U : Mat) : Args r → Args r := Fields.act ((liftMat U) *ᵥ ·)

lemma polarize_mul (U V : Mat) (u : Args r) :
    polarize U (polarize V u) = polarize (U*V) u := by
  simp only [polarize,Fields.act,mulVec_mulVec,map_mul]

lemma polarize_one (u : Args r) : polarize 1 u = u := by
  simp only [polarize,Fields.act,map_one,one_mulVec]

lemma basis_weight (U : Mat) (i : Index r) (b : Fin (r i.1) → Fin 4) :
    Fields.weight (polarize U (basis i)) b = ∏ l, liftMat U (b l) (i.2 l) := by
  unfold Fields.weight
  refine Finset.prod_congr rfl fun l _ => ?_
  change (liftMat U *ᵥ (fun j => if j = i.2 l then 1 else 0)) (b l) = _
  simp [mulVec,dotProduct]

lemma basis_change (U : Mat) (i : Index r) :
    Wightman.contract component (Fields.wick (polarize U (basis i))) =
      ∑ b : Fin (r i.1) → Fin 4, (∏ l, liftMat U (b l) (i.2 l)) •
        Wightman.contract component (Fields.wick (basis (r := r) ⟨i.1,b⟩)) := by
  rw [Wightman.contract]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [wick_weight (polarize U (basis i)) b,basis_weight,wick_basis_component]
  rw [mul_comm,mul_smul]
  rfl

lemma polarized_evaluation (hx : apartTimes x) :
    ∃ (T : MultilinearMap ℂ (fun _ : Fin n => Space r) (JointVacuum.Functional n))
      (a : JointVacuum.JointTest n), ∀ u : Fin n → Args r,
        h.schwinger u (Forward.asFour n x) = T (wickLabels u) a := by
  obtain ⟨σ,hs⟩ := hx.order
  let y := rearrange σ x
  let v := time (‖y‖+1)
  let z := Forward.asFour n (move 1 v y)
  have hz : z ∈ chamber n := positiveTimes_iff.mp (to_positive hs)
  let T := ComponentData.extend (fun i : Fin n → Index r => B i)
  refine ⟨T.domDomCongr σ,laplaceTest (Multi.delta n z),fun u => ?_⟩
  have hp : h.schwinger (u ∘ σ) (Forward.asFour n y) = h.schwinger u (Forward.asFour n x) :=
    h.permutation u σ (Forward.asFour n x)
  rw [← hp,← polarized_translate h (u ∘ σ) v (chronological_injective hs)]
  change h.fields.schwinger (u ∘ σ) z = _
  rw [h.fields.schwinger_time (TensorExample.translations h.words) _ hz,h.reading]
  rfl

lemma expand_apart (U : Mat) (i : Fin n → Index r) (hx : apartTimes x) :
    h.schwinger (polarize U ∘ (basis ∘ i)) (Forward.asFour n x) =
      ∑ b : Indices i, tensorEntry (liftMat U) i b * point h (reindex i b) x := by
  obtain ⟨T,a,he⟩ := polarized_evaluation h hx
  let f (k : Fin n) (b : Fin (r (i k).1) → Fin 4) :=
    (∏ l, liftMat U (b l) ((i k).2 l)) •
      Wightman.contract component (Fields.wick (basis (r := r) ⟨(i k).1,b⟩))
  have hf : wickLabels (polarize U ∘ (basis ∘ i)) = fun k => ∑ b, f k b :=
    funext fun k => basis_change U (i k)
  rw [he,hf,T.map_sum f,_root_.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  let c := fun k => ∏ l, liftMat U (b k l) ((i k).2 l)
  change T (fun k => c k • wickLabels (basis ∘ reindex i b) k) _ = _
  rw [T.map_smul_univ,_root_.smul_apply,point,he]
  rfl

theorem expand (U : Mat) (i : Fin n → Index r) (hx : Injective x) :
    h.schwinger (polarize U ∘ (basis ∘ i)) (Forward.asFour n x) =
      ∑ b : Indices i, tensorEntry (liftMat U) i b * point h (reindex i b) x :=
  eq_of_times (polarized_cont h _)
    (continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (point_cont h (reindex i b)))
    (fun _ hy => expand_apart h U i hy) hx

end Reverse

end TensorOS
