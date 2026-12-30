module

public import TensorOS.RealSchedules
public import TensorOS.OneGap

@[expose] public section

/-!
# Compact tensor insertions with separated temporal supports

The spatial support is unrestricted apart from compactness. Each
letter specifies its own tensor component and complex-valued probe.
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
variable {δ : ℝ}

structure Atom (r : Tag → ℕ) (δ : ℝ) where
  label : Index r
  test : Point → ℂ
  smooth : ContDiff ℝ ∞ test
  compact : HasCompactSupport test
  inside : ∀ u ∈ tsupport test, |u 0| < δ

namespace Atom

def flip (a : Atom r δ) : Atom r δ where
  label := a.label
  test u := conj (a.test (reflect u))
  smooth := Complex.conjCLE.contDiff.comp (a.smooth.comp reflect.contDiff)
  compact := (a.compact.comp_homeomorph reflect.toHomeomorph).comp_left (map_zero conj)
  inside := by
    intro u hu
    have hs := tsupport_comp_subset (g := conj) (map_zero conj) (a.test ∘ reflect) hu
    have ht := a.inside _ (tsupport_comp_subset_preimage a.test reflect.continuous hs)
    change |if (0 : Fin 4) = 0 then -u 0 else u 0| < _ at ht
    simpa using ht

@[simp] theorem flip_flip (a : Atom r δ) : a.flip.flip = a := by
  have he : a.flip.flip.test = a.test := by funext x; simp [flip]
  cases a
  exact Atom.mk.injEq .. |>.mpr ⟨rfl,he⟩

def atTime (a : Atom r δ) (s : ℝ) (u : Point) := a.test (u - time s)

lemma time_support (a : Atom r δ) (s : ℝ) {u : Point} (hu : u ∈ tsupport (a.atTime s)) :
    |u 0 - s| < δ := by
  have hs := tsupport_comp_subset_preimage a.test
    (continuous_id.sub (continuous_const (y := time s))) hu
  simpa using a.inside (u-time s) hs

lemma atTime_compact (a : Atom r δ) (s : ℝ) : HasCompactSupport (a.atTime s) := by
  simpa only [atTime,sub_eq_add_neg,comp_def] using!
    a.compact.comp_homeomorph (Homeomorph.addRight (-time s))

def tensor (a : Fin n → Atom r δ) (t : Fin n → ℝ) (x : Events n) :=
  ∏ i, (a i).atTime (t i) (x i)

lemma tensor_smooth (a : Fin n → Atom r δ) (t : Fin n → ℝ) :
    ContDiff ℝ ∞ (tensor a t) :=
  contDiff_prod (f := fun i (x : Events n) => (a i).atTime (t i) (x i))
    fun i _ => (a i).smooth.comp ((contDiff_apply ℝ (fun _ => Point) i).sub contDiff_const)

lemma tensor_support (a : Fin n → Atom r δ) (t : Fin n → ℝ) {x : Events n}
    (hx : x ∈ tsupport (tensor a t)) (i : Fin n) : x i ∈ tsupport ((a i).atTime (t i)) := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply i)) hx
  intro u hu
  exact subset_closure (fun he => hu (Finset.prod_eq_zero (Finset.mem_univ i) he))

lemma tensor_compact (a : Fin n → Atom r δ) (t : Fin n → ℝ) : HasCompactSupport (tensor a t) := by
  have h := isCompact_pi_infinite (X := fun _ : Fin n => Point)
    (s := fun i => tsupport ((a i).atTime (t i))) (fun i => (a i).atTime_compact (t i))
  exact h.of_isClosed_subset (isClosed_tsupport _) fun _ hx => tensor_support a t hx

def joint (a : Fin n → Atom r δ) (t : Fin n → ℝ) : Test n :=
  (tensor_compact a t).toSchwartzMap (tensor_smooth a t)

lemma ordering (a : Fin n → Atom r δ) {t : Fin n → ℝ} (ht : Safe δ t) :
    tsupport ⇑(joint a t) ⊆ positiveTimes n := by
  intro x hx
  have hs (i) := abs_lt.mp ((a i).time_support _ (tensor_support a t hx i))
  exact ⟨fun i j h => by change x i 0 < x j 0; linarith [hs i,hs j,ht.2 i j h],
    fun i => by linarith [hs i,ht.1 i]⟩

def packet (a : Fin n → Atom r δ) (t : Fin n → ℝ) (ht : Safe δ t) : Packet r :=
  ⟨n,label ∘ a,joint a t,ordering a ht⟩

end Atom

end TensorOS
