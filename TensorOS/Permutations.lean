module

public import TensorOS.WeakCovariance

@[expose] public section

/-!
# Permutation symmetry and ordered overlaps

The labels and the events are permuted together. Test functions use
the inverse action. At rank zero the condition is ordinary bosonic E3.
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
variable {S : Distributions r} {F : AnalyticData.Family r}

def E3 (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (σ : Equiv.Perm (Fin n))
    (f g : ZeroTest n), (∀ y, g.val y = f.val (y ∘ σ.symm)) →
      S (i ∘ σ) g = S i f

def rearrange (σ : Equiv.Perm (Fin n)) : Events n ≃L[ℝ] Events n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => x ∘ σ
    invFun := fun y => y ∘ σ.symm
    left_inv := fun _ => funext fun _ => by simp
    right_inv := fun _ => funext fun _ => by simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma rearrange_volume (σ : Equiv.Perm (Fin n)) : MeasurePreserving (rearrange σ) := by
  have hm := (rearrange σ).continuous.measurable
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (rearrange σ) ⁻¹' Set.pi univ s = Set.pi univ (s ∘ σ.symm) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    change (∀ k, x (σ k) ∈ s k) ↔ (∀ k, x k ∈ s (σ.symm k))
    exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => by simpa using h (σ k)⟩
  rw [he, volume_pi_pi]
  exact Equiv.prod_comp σ.symm (fun k => volume (s k))

def permTest (σ : Equiv.Perm (Fin n)) (f : Test n) :=
  JointVacuum.changeVariables (rearrange σ).symm f

lemma permTest_apply (σ : Equiv.Perm (Fin n)) (f : Test n) (x : Events n) :
    permTest σ f (rearrange σ x) = f x :=
  congrArg f ((rearrange σ).symm_apply_apply x)

lemma permTest_compact (σ : Equiv.Perm (Fin n)) {f : Test n} (hc : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(permTest σ f) :=
  hc.comp_homeomorph (rearrange σ).symm.toHomeomorph

lemma permTest_support (σ : Equiv.Perm (Fin n)) {f : Test n} {V : Set (Events n)}
    (hs : ∀ x ∈ tsupport ⇑f, rearrange σ x ∈ V) : tsupport ⇑(permTest σ f) ⊆ V := by
  intro x hx
  have h := hs _ (tsupport_comp_subset_preimage f (rearrange σ).symm.continuous hx)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

lemma perm_pair (σ : Equiv.Perm (Fin n)) (f : Test n) (A : Events n → ℂ) :
    (∫ y, A y * permTest σ f y) = ∫ x, A (rearrange σ x) * f x := by
  rw [← (rearrange_volume σ).integral_comp (rearrange σ).toHomeomorph.measurableEmbedding]
  simp only [permTest_apply]

theorem OrderedDensity.permuted {A : Schwinger r} (h : OrderedDensity S A) (e : E3 S) (i : Fin n → Index r)
    (σ : Equiv.Perm (Fin n)) (f : ZeroTest n) (hc : HasCompactSupport ⇑f.val)
    (hs : ∀ x ∈ tsupport ⇑f.val, rearrange σ x ∈ chronological n) :
    S i f = ∫ x, A (i ∘ σ) (rearrange σ x) * f.val x := by
  have hh := permTest_support σ hs
  let g : ZeroTest n := ⟨permTest σ f.val, flat_off fun _ hx => chronological_injective (hh hx)⟩
  exact (e i σ f g (fun _ => rfl)).symm.trans
    ((h.pairing _ g (permTest_compact σ hc) hh).trans (perm_pair σ f.val _))

def common (U : Mat) (σ : Equiv.Perm (Fin n)) : Set (Events n) :=
  move U 0 ⁻¹' chronological n ∩ rearrange σ ⁻¹' chronological n

lemma common_open (U : Mat) (σ : Equiv.Perm (Fin n)) : IsOpen (common U σ) :=
  ((chronological_open n).preimage (contDiff_move U 0).continuous).inter
    ((chronological_open n).preimage (rearrange σ).continuous)

lemma common_clear {U : Mat} {σ : Equiv.Perm (Fin n)} {x : Events n}
    (hx : x ∈ common U σ) : Injective x := by
  intro i j hij
  apply chronological_injective (x := move U 0 x) hx.1
  simp only [move, hij]

theorem common_trace (h : Matches S F) (hf : Holomorphic F) (e : E1 S) (e₃ : E3 S)
    {U : Mat} (hu : Rotation U) (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    {x : Events n} (hx : x ∈ common U σ) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b *
        euclideanTrace F (reindex i b) (move U 0 x)) =
      euclideanTrace F (i ∘ σ) (rearrange σ x) := by
  let A := fun b : Indices i => euclideanTrace F (reindex i b) ∘ move U 0
  let c := fun b : Indices i => tensorEntry (liftMat U) i b
  have hd (b : Indices i) : ContinuousOn (A b) (common U σ) :=
    (hf.trace _).comp (contDiff_move U 0).continuous.continuousOn fun _ hz => hz.1
  have h₁ : ContinuousOn (fun y => ∑ b : Indices i, c b * A b y) (common U σ) :=
    continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (hd b)
  have h₂ : ContinuousOn (euclideanTrace F (i ∘ σ) ∘ rearrange σ) (common U σ) :=
    (hf.trace _).comp (rearrange σ).continuous.continuousOn fun _ hz => hz.2
  refine recover (common_open U σ) (fun _ => common_clear) h₁ h₂ ?_ hx
  intro f hc hs
  have hs' : ∀ y ∈ tsupport ⇑f.val, Injective y := fun _ hz => common_clear (hs hz)
  have hm : ∀ y ∈ tsupport ⇑f.val, move U 0 y ∈ chronological n := fun _ hz => (hs hz).1
  have hi (b : Indices i) (_ : b ∈ Finset.univ) :=
    (pairing_integrable (common_open U σ) (hd b) hc hs).const_mul (c b)
  simp only [Function.comp_apply,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi, ← (h.density hf).permuted e₃ i σ f hc (fun _ hz => (hs hz).2),
    ← e.affine i hu 0 f hc hs']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, (h.density hf).moved _ hu 0 f hc hs' hm]
  rfl

end TensorOS
