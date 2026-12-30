module

public import TensorOS.Wick
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-!
# Zero-diagonal tests and local recovery of continuous densities

The domain is the Schwartz subspace with all jets zero on every
coincidence diagonal, as in OS I. The local uniqueness statement only
tests functions with compact support away from the diagonals.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}

def diagonals (n : ℕ) : Set (Events n) := {x | ∃ j k, j ≠ k ∧ x j = x k}

lemma off_diagonals {x : Events n} : x ∉ diagonals n ↔ Injective x := by
  exact ⟨fun h i j he => by_contra fun hn => h ⟨i,j,hn,he⟩,
    fun h ⟨_,_,hne,he⟩ => hne (h he)⟩

/-- All derivatives, including the zeroth, vanish on the diagonals. -/
def Flat (f : Test n) : Prop := ∀ (k : ℕ) (x : Events n), x ∈ diagonals n →
  iteratedFDeriv ℝ k f x = 0

lemma flat_off {f : Test n} (h : ∀ x ∈ tsupport ⇑f, Injective x) : Flat f := by
  intro k x hx
  apply image_eq_zero_of_notMem_tsupport
  exact fun hu => off_diagonals.mpr (h x (tsupport_iteratedFDeriv_subset k hu)) hx

def zeroDiagonal (n : ℕ) : Submodule ℂ (Test n) where
  carrier := {f | Flat f}
  zero_mem' := flat_off (by simp)
  add_mem' := by
    intro f g h k m x hx
    change iteratedFDeriv ℝ m (⇑f + ⇑g) x = 0
    rw [iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt,
        h m x hx, k m x hx, zero_add]
  smul_mem' := by
    intro c f h m x hx
    change iteratedFDeriv ℝ m (c • ⇑f) x = 0
    rw [iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, h m x hx, smul_zero]

abbrev ZeroTest (n : ℕ) := ↥(zeroDiagonal n)
abbrev Distributions (r : Tag → ℕ) :=
  ∀ {n : ℕ}, (Fin n → Index r) → (ZeroTest n →L[ℂ] ℂ)

def Matches (S : Distributions r) (F : AnalyticData.Family r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n),
    HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ chronological n →
      S i f = ∫ x, euclideanTrace F i x * f.val x

lemma Holomorphic.trace {F : AnalyticData.Family r} (h : Holomorphic F) (i : Fin n → Index r) :
    ContinuousOn (euclideanTrace F i) (chronological n) :=
  continuousOn_const.mul ((h i).continuousOn.comp (wick_continuous n).continuousOn
    fun _ hx => wick_mem.mpr hx)

variable {A B : Events n → ℂ} {V : Set (Events n)}

/-- No implicit appeal to Lean's value of the integral of a non-integrable function. -/
lemma pairing_integrable (ho : IsOpen V) (ha : ContinuousOn A V) {f : Test n}
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ V) :
    Integrable (fun x => A x * f x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hf.mul_left
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ V
  · exact (ha.continuousAt (ho.mem_nhds hx)).mul f.continuous.continuousAt
  · refine (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with t ht
    change f t = 0 at ht
    simp [ht]

theorem recover (ho : IsOpen V) (hv : ∀ x ∈ V, Injective x)
    (ha : ContinuousOn A V) (hb : ContinuousOn B V)
    (he : ∀ f : ZeroTest n, HasCompactSupport ⇑f.val → tsupport ⇑f.val ⊆ V →
      (∫ x, A x * f.val x) = ∫ x, B x * f.val x) : EqOn A B V := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho ha hb
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
  suffices ∀ᵐ x ∂volume, x ∈ V → (A - B) x = 0 from
    this.mono fun _ h hx => sub_eq_zero.mp (h hx)
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((ha.sub hb).locallyIntegrableOn ho.measurableSet)
  intro u hu hc hs
  have hk := hc.comp_left (g := Complex.ofRealCLM) (map_zero _)
  let f : Test n := hk.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu)
  have hfc : HasCompactSupport ⇑f := hk
  have hsub : tsupport ⇑f ⊆ V :=
    (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) u).trans hs
  have h := he ⟨f, flat_off fun x hx => hv x (hsub hx)⟩ hfc hsub
  change (∫ x, A x * f x) = ∫ x, B x * f x at h
  rw [← sub_eq_zero, ← integral_sub (pairing_integrable ho ha hfc hsub)
    (pairing_integrable ho hb hfc hsub)] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  change u x • (A x - B x) = A x * (u x : ℂ) - B x * (u x : ℂ)
  rw [Complex.real_smul, mul_comm, sub_mul]

theorem Matches.unique {S : Distributions r} {F G : AnalyticData.Family r}
    (h : Matches S F) (k : Matches S G) (hf : Holomorphic F) (hg : Holomorphic G)
    (i : Fin n → Index r) : EqOn (F i) (G i) (domain (afterFirst n)) := by
  apply hf.unique hg _ i
  intro m j x hx
  exact recover (chronological_open m) (fun _ => chronological_injective)
    (hf.trace j) (hg.trace j) (fun f hc hs => (h j f hc hs).symm.trans (k j f hc hs)) hx

end TensorOS
