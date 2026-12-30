module

public import TensorOS.WeakJump
public import TensorOS.Reduction

@[expose] public section

/-!
# Distributional locality from permutation symmetry

Only E1, E3, the ordered pairing and the existence of a represented
family are used here. The positive form and clustering are independent
of this argument.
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
open ComponentData (Kernels)
open JointVacuum (adjacent spacelike permute Positions)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r} {B : Kernels r}

theorem E3.exchange_test (e₃ : E3 S) (e : E1 S) (h : Matches S F)
    (hb : AnalyticData.Represents F B) (i : Fin (n+2) → Index r) (k : Fin (n+1))
    (f : Test (n+2)) (hc : HasCompactSupport ⇑f) (hs : tsupport f ⊆ Apart k) :
    B i (transport _ f) = B (i ∘ adjacent k) (transport _ (permTest (adjacent k) f)) := by
  have ha := ((hb i).boundary f).comp (heights_limit k)
  have hd := ((hb (i ∘ adjacent k)).boundary (permTest (adjacent k) f)).comp (heights_limit k)
  have hz := weakJump_zero h (represented_holomorphic hb) e e₃ i k f hc hs
  exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub hd) hz)

lemma apart_chart (k : Fin (n+1)) (x : Positions (n+2)) :
    chart _ x ∈ Apart k ↔ x ∈ spacelike k := by
  have he (v : Point) : square (-v) = square v := by simp [square,spaceSq]
  change 0 < square (front (x k.succ) - front (x k.castSucc)) ↔ _
  rw [← he,neg_sub,← map_sub,square_front,neg_pos]
  rfl

lemma perm_transport (σ : Equiv.Perm (Fin n)) (f : Test n) :
    transport _ (permTest σ f) = permute σ (transport _ f) := by
  exact SchwartzMap.ext fun _ => rfl

theorem E3.localAt (e₃ : E3 S) (e : E1 S) (h : Matches S F)
    (hb : AnalyticData.Represents F B) (n : ℕ) : ComponentData.LocalAt B n := by
  intro i k u hc hs
  let f := (transport _).symm u
  have h₁ : HasCompactSupport ⇑f := hc.comp_homeomorph (chart _).symm.toHomeomorph
  have h₂ : tsupport f ⊆ Apart k := by
    intro x hx
    have hx' := hs (tsupport_comp_subset_preimage u (chart _).symm.continuous hx)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (apart_chart k ((chart _).symm x)).mpr hx'
  have he := e₃.exchange_test e h hb i k f h₁ h₂
  simpa only [perm_transport,f,ContinuousLinearEquiv.apply_symm_apply] using he

theorem E3.locality (e₃ : E3 S) (e : E1 S) (h : Matches S F)
    (hr : AnalyticData.Regular F) : AnalyticData.Local F :=
  let hb : AnalyticData.Represents F (AnalyticData.Regular.boundary hr) :=
    AnalyticData.Regular.represents hr
  hb.local_iff.mpr (e₃.localAt e h hb)

end TensorOS
