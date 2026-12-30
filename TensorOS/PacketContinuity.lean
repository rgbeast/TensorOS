module

public import TensorOS.Smearing

@[expose] public section

/-!
# Strong continuity in the joint Schwartz tests and compact support reduction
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
open JointVacuum (onEach changeVariables cross_continuous cross_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {S : Distributions r} {A : Schwinger r}

theorem reflected_cont (n m : ℕ) : Continuous (Function.uncurry (@reflectedProduct n m)) := by
  let T := changeVariables (onEach reflect n)
  have he : Function.uncurry (@reflectedProduct n m) =
      (fun p : Test n × Test m => (transport (n+m)).symm
        (JointVacuum.cross (Lists.Cut.atLength n m) (transport n (T p.1)) (transport m p.2))) := by
    funext p
    apply (transport (n+m)).injective
    rw [Function.uncurry_apply_pair,reflectedProduct,transport_conj_tensor,
      ContinuousLinearEquiv.apply_symm_apply,cross_order]
  rw [he]
  let H (p : Test n × Test m) := (transport n (T p.1),transport m p.2)
  have hH : Continuous H :=
    ((transport n).continuous.comp (T.continuous.comp continuous_fst)).prodMk
      ((transport m).continuous.comp continuous_snd)
  have hc := (cross_continuous (Lists.Cut.atLength n m)).comp hH
  exact (transport (n+m)).symm.continuous.comp hc

abbrev SupportedTest (n : ℕ) := {f : Test n // tsupport ⇑f ⊆ positiveTimes n}

def packetOf (i : Fin n → Index r) (f : SupportedTest n) : Packet r :=
  ⟨n,i,f.val,f.property⟩

theorem reflected_form_cont (S : Distributions r) (i : Fin n → Index r) (j : Fin m → Index r) :
    Continuous (fun a : SupportedTest n × SupportedTest m =>
      reflectedForm S (packetOf i a.1) (packetOf j a.2)) := by
  let P (a : SupportedTest n × SupportedTest m) : ZeroTest (n+m) :=
    (packetOf i a.1).pair (packetOf j a.2)
  have hp : Continuous P := by
    apply continuous_induced_rng.mpr
    let H (a : SupportedTest n × SupportedTest m) := (a.1.val,a.2.val)
    have hh : Continuous H := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    change Continuous (Function.uncurry (@reflectedProduct n m) ∘ H)
    exact (reflected_cont n m).comp hh
  exact (continuous_const (y := parity i)).mul ((S (joined i j)).continuous.comp hp)

theorem E2.vector_cont (e : E2 S) (i : Fin n → Index r) :
    Continuous (fun f => e.vector (packetOf i f)) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply VectorLimits.gram_continuousAt
  simp only [e.gram]
  exact (reflected_form_cont S i i).continuousAt

def shorten (a : Packet r) (t : ℝ) : SupportedTest a.size := by
  refine ⟨a.test - Carriers.tail a.test t, (tsupport_sub _ _).trans (union_subset a.support ?_)⟩
  exact (tsupport_smul_subset_right _ (⇑a.test)).trans a.support

lemma shorten_limit (a : Packet r) :
    Tendsto (shorten a) atTop (𝓝 (⟨a.test,a.support⟩ : SupportedTest a.size)) := by
  rw [tendsto_subtype_rng]
  simpa only [sub_zero] using! (tendsto_const_nhds (x := a.test)).sub (Carriers.tail_small a.test)

theorem E2.state_total (e : E2 S) (h : OrderedDensity S A) : Last.Total e.state := by
  apply Reeh.total_of_inner
  intro u hu
  apply e.reflectionSpace.total.test
  intro a
  have he := ((e.vector_cont a.labels).continuousAt.tendsto.comp (shorten_limit a))
  have ht := (tendsto_const_nhds.inner (𝕜 := ℂ) (x := u) he)
  have hv : ⟪u,e.vector a⟫_ℂ = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr fun t =>
      (e.compact_perp h (a := packetOf a.labels (shorten a t))
        (Carriers.compact a.test t) hu).symm)
  change ⟪e.vector a,u⟫_ℂ = 0
  rw [← inner_conj_symm,hv,map_zero]

end TensorOS
