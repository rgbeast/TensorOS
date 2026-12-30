module

public import TensorOS.PointGap
public import TensorOS.TraceRigidity

@[expose] public section

/-!
# Positive ordered probes determine a Euclidean partner

The comparison hierarchy needs only translation and rotation covariance
and bosonic symmetry. In particular no normalization or growth hypothesis
has to be imported from a proposed reverse construction.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
open ComponentData (Kernels)
variable {S R : Distributions r} {B : Kernels r}

theorem E1a.ordered_eq (s : E1a S) (t : E1a R) (i : Fin n → Index r)
    (h : ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ positiveTimes n →
      S i f = R i f) (f : ZeroTest n) (hf : HasCompactSupport ⇑f.val)
    (hs : tsupport ⇑f.val ⊆ chronological n) : S i f = R i f := by
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuousOn continuousOn_id
  let v := time (C+1)
  let u := fun _ : Fin n => v
  have hm : tsupport ⇑(shiftTest v f.val) ⊆ positiveTimes n := by
    intro y hy
    have ht : y-u ∈ tsupport ⇑f.val :=
      tsupport_comp_subset_preimage f.val (continuous_id.sub (continuous_const (y := u))) hy
    refine ⟨?_,fun k => ?_⟩
    · simpa only [show (fun _ : Fin n => v) = u from rfl,sub_add_cancel] using
        chronological_translate (hs ht) v
    have hh : ‖(y-u) k 0‖ ≤ C :=
      (norm_le_pi_norm ((y-u) k) 0).trans ((norm_le_pi_norm (y-u) k).trans (hC _ ht))
    simp only [Pi.sub_apply,u,v,time_time,Real.norm_eq_abs,abs_le] at hh
    linarith
  let g : ZeroTest n := ⟨shiftTest v f.val,flat_off fun _ hy => chronological_injective (hm hy).1⟩
  have he : ∀ y, f.val y = g.val (fun k => y k + v) := by
    intro y
    change f.val y = f.val (y+u-u)
    rw [add_sub_cancel_right]
  have hg : HasCompactSupport ⇑g.val := hf.comp_homeomorph (Homeomorph.subRight u)
  rw [← s i v g f he,← t i v g f he,h g hg hm]

theorem FullBoundary.positive_unique (b : FullBoundary S B) (s : E1a S) (e : E1 R) (q : E3 R)
    (h : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n), HasCompactSupport ⇑f.val →
      tsupport ⇑f.val ⊆ positiveTimes n → S i f = R i f) : @S = @R := by
  obtain ⟨F,m,u⟩ := b.ordered
  have hb : Boundary R B := by
    refine ⟨F,?_,u⟩
    intro n i f hf ho
    rw [← s.ordered_eq e.translation i (h i) f hf ho]
    exact m i f hf ho
  exact b.left_unique (hb.full e q)

end TensorOS
