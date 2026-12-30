module

public import TensorOS.DerivativeCaps

@[expose] public section

/-!
# Uniform derivatives and support radii of probe products

The order parameter N is shared by all sites. The product bound
is uniform under real translations, including at reflected copies.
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
open scoped ContDiff
open Gaps
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {δ R : ℝ} {p N : ℕ}

lemma time_norm (s : ℝ) : ‖time s‖ ≤ |s| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  by_cases hi : i = 0 <;> simp [time,hi]

lemma reflect_contract (x : Point) : ‖reflect x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖if i = 0 then -x i else x i‖ ≤ _
  split <;> simpa using norm_le_pi_norm x i

namespace Atom

def probes (L : Set (Index r)) (δ R : ℝ) (p : ℕ) : Set (Atom r δ) :=
  {a | a.label ∈ L ∧ (∀ u ∈ tsupport a.test, ‖u‖ ≤ R) ∧ Gevrey a.test R p}

variable {L : Set (Index r)}

lemma probes_stable (L : Set (Index r)) (δ R : ℝ) (p : ℕ) : Stable (probes L δ R p) := by
  intro a ha
  refine ⟨ha.1,fun u hu => ?_,fun N => ?_⟩
  · have hs := tsupport_comp_subset (g := conj) (map_zero conj) (a.test ∘ reflect) hu
    have ht := ha.2.1 _ (tsupport_comp_subset_preimage a.test reflect.continuous hs)
    have he := reflect_contract (reflect u)
    rw [reflect_twice] at he
    exact he.trans ht
  exact ((ha.2.2 N).contract a.smooth reflect.toContinuousLinearMap reflect_contract).conjugate

theorem tensor_cap {a : Fin n → Atom r δ} (ha : ∀ i, a i ∈ probes L δ R p) (t : Fin n → ℝ)
    (N : ℕ) : Cap (tensor a t) (R^n) (n * (R*((N:ℝ)+1)^p)) N := by
  let f (i : Fin n) (x : Events n) := (a i).atTime (t i) (x i)
  have hs (i : Fin n) : ContDiff ℝ ∞ (f i) :=
    (a i).smooth.comp ((contDiff_apply ℝ (fun _ => Point) i).sub contDiff_const)
  have h (i) : Cap (f i) R (R*((N:ℝ)+1)^p) N :=
    (((ha i).2.2 N).sub (time (t i))).contract
      ((a i).smooth.comp (contDiff_id.sub contDiff_const))
      (ContinuousLinearMap.proj i : Events n →L[ℝ] Point) fun x => norm_le_pi_norm x i
  simpa only [Finset.card_univ,Fintype.card_fin] using! Cap.prod Finset.univ hs h

lemma tensor_radius {a : Fin n → Atom r δ} (ha : ∀ i, a i ∈ probes L δ R p)
    (hn : 0 < n) (hr : 1 ≤ R) (hd : 0 < δ) (hδ : δ ≤ R) {t : Fin n → ℝ}
    (ht : Safe δ t) (hb : ∀ i, t i ≤ n*(2*δ+2))
    {x : Events n} (hx : x ∈ tsupport (tensor a t)) : ‖x‖ ≤ n*(5*R) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hs : x i - time (t i) ∈ tsupport (a i).test :=
    tsupport_comp_subset_preimage (a i).test
      (continuous_id.sub (continuous_const (y := time (t i)))) (tensor_support a t hx i)
  have he := (norm_add_le _ _).trans (add_le_add ((ha i).2.1 _ hs) (time_norm (t i)))
  rw [sub_add_cancel,abs_of_pos (hd.trans_le (ht.1 i))] at he
  nlinarith [hb i]

end Atom

end TensorOS
