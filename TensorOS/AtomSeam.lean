module

public import TensorOS.Atoms
public import TensorOS.Localization

@[expose] public section

/-!
# Re-expressing a product of real probes at a reflection seam

The left list is reversed, conjugated and time reflected. Its tensor
parity has square one. Translation invariance removes the moving center
of the seam without any assumption on absolute time.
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
open Gaps
open scoped Classical
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {δ : ℝ} {m : ℕ} {S : Distributions r}

lemma time_sub (s t : ℝ) : time (s-t) = time s - time t := by
  rw [eq_sub_iff_add_eq,← time_add,sub_add_cancel]

namespace Atom

def value (S : Distributions r) (a : Fin n → Atom r δ) (x : Fin n → ℝ) :=
  if h : tsupport ⇑(joint a x) ⊆ chronological n then
    S (label ∘ a) ⟨joint a x,flat_off fun _ hu => chronological_injective (h hu)⟩
  else 0

lemma value_safe (S : Distributions r) (a : Fin n → Atom r δ) (x : Fin n → ℝ) (h : Safe δ x) :
    value S a x = S (label ∘ a) (packet a x h).zeroTest := by
  rw [value,dite_eq_left (show tsupport ⇑(joint a x) ⊆ chronological n from
    fun _ hu => (ordering a h hu).1)]
  rfl

lemma seam_apply (a : Fin n → Atom r δ) (b : Fin m → Atom r δ) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (c s : ℝ) (z : Events (n+m)) :
    tensor (joined (flip ∘ a) b) (arrange x y c s) (fun i => z i + time c) =
      conj (tensor a x (first n m z)) * tensor b y (second n m z - fun _ => time s) := by
  rw [tensor,Fin.prod_univ_add,← Equiv.prod_comp (@Fin.revPerm n),tensor,tensor,map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [joined,join_order,Fin.append_left,Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev,
      arrange,atTime,flip,first,time_sub,map_sub,map_add,reflect_time]
    congr 2
    abel
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [joined,join_order,Fin.append_right,arrange,atTime,second,Function.comp_apply,
      Pi.sub_apply,time_add]
    congr 1
    abel

variable (a : Fin n → Atom r δ) (b : Fin m → Atom r δ) (x : Fin n → ℝ) (y : Fin m → ℝ)
  (hx : Safe δ x) (hy : Safe δ y) (c s : ℝ) (hs : 0 ≤ s)

lemma seam_pair (z : Events (n+m)) :
    ((packet a x hx).pair ((packet b y hy).later s hs)).val z =
      joint (joined (flip ∘ a) b) (arrange x y c s) (fun i => z i + time c) := by
  change reflectedProduct (joint a x) (shiftTest (time s) (joint b y)) z = _
  rw [reflected_apply]
  exact (seam_apply a b x y c s z).symm

include hx hy hs in
lemma seam_support :
    tsupport ⇑(joint (joined (flip ∘ a) b) (arrange x y c s)) ⊆ chronological (n+m) := by
  let P := (packet a x hx).pair ((packet b y hy).later s hs)
  let shift (z : Events (n+m)) := z - fun _ => time c
  have hc : Continuous shift := continuous_id.sub continuous_const
  have he : ⇑(joint (joined (flip ∘ a) b) (arrange x y c s)) = P.val ∘ shift := by
    funext z
    refine Eq.trans ?_ (seam_pair a b x y hx hy c s hs (shift z)).symm
    simp [shift]
  intro z hz
  rw [he] at hz
  have hm := (packet a x hx).ordered ((packet b y hy).later s hs)
    (tsupport_comp_subset_preimage P.val hc hz)
  change StrictMono (fun i => shift z i 0) at hm
  intro i j hij
  simpa [shift] using hm hij

include hx hy hs in
theorem law (et : E1a S) :
    value S (joined (flip ∘ a) b) (arrange x y c s) =
      parity (label ∘ a) * gap S (packet a x hx) (packet b y hy) s := by
  rw [value,dite_eq_left (seam_support a b x y hx hy c s hs),
    gap_eq S _ _ hs,reflectedForm]
  change _ = parity (label ∘ a) * (parity (label ∘ a) * _)
  have hl : label ∘ joined (flip ∘ a) b = joined (label ∘ a) (label ∘ b) := by
    unfold joined
    rw [Lists.Cut.join_map]
    rfl
  rw [← mul_assoc,parity_sq,one_mul,hl]
  exact et _ (time c) _ _ (seam_pair a b x y hx hy c s hs)

end Atom

end TensorOS
