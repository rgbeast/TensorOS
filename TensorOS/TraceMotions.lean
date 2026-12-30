module

public import TensorOS.AnalyticTrace
public import TensorOS.FullDensity

@[expose] public section

/-!
# Pointwise Euclidean symmetries away from coincidence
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
open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}

lemma move_clear {U : Mat} (hu : Rotation U) (v : Point) :
    MapsTo (move U v) (clear n) (clear n) := by
  intro x hx a b he
  have hh := congrArg (fun y : Point => Uᵀ *ᵥ (y-v)) he
  simp only [move,add_sub_cancel_right,mulVec_mulVec,hu.1,one_mulVec] at hh
  exact hx hh

lemma rearrange_clear (σ : Equiv.Perm (Fin n)) :
    MapsTo (rearrange σ) (clear n) (clear n) :=
  fun _ hx => (show Injective _ from hx).comp σ.injective

theorem WickPair.density (h : WickPair S F) : FullDensity S (euclideanTrace F) :=
  ⟨fun i => h.real_analytic i,fun i => h.moderate i,fun i => h.pair i⟩

namespace FullDensity
variable {D : Schwinger r}

theorem permuted (h : FullDensity S D) (e₃ : E3 S) (σ : Equiv.Perm (Fin n))
    (i : Fin n → Index r) (hx : Injective x) :
    D (i ∘ σ) (rearrange σ x) = D i x := by
  have hh := (h.moderate (i ∘ σ)).continuous.comp (rearrange σ).continuous.continuousOn
    (rearrange_clear σ)
  refine TensorOS.recover (clear_open _) (fun _ hy => hy) hh (h.moderate i).continuous ?_ hx
  intro f _ hs
  have hp := permTest_support σ (fun _ hy => rearrange_clear σ (hs hy))
  let g : ZeroTest n := ⟨permTest σ f.val,flat_off fun _ hy => hp hy⟩
  exact (perm_pair σ f.val _).symm.trans ((h.pair _ g).symm.trans
    ((e₃ i σ f g fun _ => rfl).trans (h.pair i f)))

theorem affine (h : FullDensity S D) (e : E1 S) {U : Mat} (hu : Rotation U)
    (v : Point) (i : Fin n → Index r) (hx : Injective x) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b *
      D (reindex i b) (move U v x)) = D i x := by
  let A := fun b : Indices i => D (reindex i b) ∘ move U v
  let c := fun b : Indices i => tensorEntry (liftMat U) i b
  have hd (b : Indices i) : ContinuousOn (A b) (clear n) :=
    (h.moderate _).continuous.comp (contDiff_move U v).continuous.continuousOn (move_clear hu v)
  have hm : ContinuousOn (fun y => ∑ b, c b * A b y) (clear n) :=
    continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (hd b)
  refine TensorOS.recover (clear_open _) (fun _ hy => hy) hm (h.moderate i).continuous ?_ hx
  intro f hc hs
  have hs' : ∀ y ∈ tsupport ⇑f.val, Injective y := fun _ hy => hs hy
  have hi (b : Indices i) (_ : b ∈ Finset.univ) :=
    (pairing_integrable (clear_open n) (hd b) hc hs).const_mul (c b)
  rw [← h.pair i f,← e.affine i hu v f hc hs']
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,h.pair,push_pair]
  rfl

theorem translate (h : FullDensity S D) (e : E1a S) (a : Point) (i : Fin n → Index r)
    (hx : Injective x) :
    D i (move 1 a x) = D i x := by
  have hu : Rotation 1 := by simp [Rotation]
  have hh := (h.moderate i).continuous.comp (contDiff_move 1 a).continuous.continuousOn
    (move_clear hu a)
  refine TensorOS.recover (clear_open _) (fun _ hy => hy) hh (h.moderate i).continuous ?_ hx
  intro f hc hs
  let g := push hu a f hc (fun _ hy => hs hy)
  have he : S i g = S i f := e i a g f fun y => by
    have hy : move 1 a y = fun k => y k + a := funext fun k => by simp [move]
    rw [← hy]
    exact (push_apply hu a f hc (fun _ hm => hs hm) y).symm
  exact (push_pair hu a f hc (fun _ hy => hs hy) _).symm.trans
    ((h.pair _ g).symm.trans (he.trans (h.pair i f)))

end FullDensity

end TensorOS
