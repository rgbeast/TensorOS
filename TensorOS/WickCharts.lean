module

public import TensorOS.Permutations

@[expose] public section

/-!
# Wick points in common tubes

The real projection of a configuration written as Dx + i Dy is x.
If the original configuration is in a tube, its projected real times
are strictly increasing. Projection commutes with all Euclidean rotations
and permutations. This provides an open Wick patch in every nonempty
intersection used below.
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
open Wightman.Multiplet (multiplier)
open Complex (I)
open Forward (Directions imagPart)
variable {n : ℕ}

abbrev tube (n : ℕ) := domain (afterFirst n)

lemma step_succ (y : Events (n+1)) (i : Fin n) :
    Forward.step y i.succ = y i.succ - y i.castSucc := by
  rw [Forward.step,dite_eq_right (by simp)]
  rfl

def Timelike (x : Point) : Prop := 0 < x 0 ∧ square x < 0

lemma directions_succ {y : Events (n+1)} :
    y ∈ Directions (afterFirst (n+1)) ↔ ∀ i : Fin n, Timelike (y i.succ - y i.castSucc) := by
  rw [Forward.directions_iff]
  refine ⟨fun h i => ?_,fun h i hi => ?_⟩
  · rw [← step_succ]
    exact h _ (by simp [afterFirst])
  · cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rw [step_succ]; exact h i

lemma tube_succ {z : ComplexPoints (n+1)} :
    z ∈ tube (n+1) ↔ ∀ i : Fin n, Timelike (imagPart z i.succ - imagPart z i.castSucc) :=
  directions_succ

def wickMap (n : ℕ) : Events n →ₗ[ℝ] ComplexPoints n :=
  (Forward.wickLinear n).comp (Forward.asFour n).toLinearEquiv.toLinearMap

lemma wickMap_apply (x : Events n) : wickMap n x = wick x := (wick_asFour x).symm

theorem wick_span (z : ComplexPoints n) : ∃ x y, wick x + I • wick y = z := by
  obtain ⟨a,b,e⟩ := Forward.wick_span z
  exact ⟨(Forward.asFour n).symm a,(Forward.asFour n).symm b,
    by rw [wick_asFour,wick_asFour,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply,e]⟩

lemma tube_project {x y : Events n} (h : wick x + I • wick y ∈ tube n) :
    x ∈ chronological n := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    change StrictMono (fun i => x i 0)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have ht := ((tube_succ.mp h) i).1
    simpa [imagPart,wick,multiplier] using ht

def complexMatrix (U : Mat) : CMat := Matrix.of fun i j =>
  multiplier i * (U i j : ℂ) * (multiplier j)⁻¹

def rotateC (U : Mat) (n : ℕ) : ComplexPoints n →L[ℂ] ComplexPoints n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z k => complexMatrix U *ᵥ z k
    map_add' := by intro u v; funext k; exact mulVec_add _ _ _
    map_smul' := by intro c u; funext k; exact mulVec_smul (complexMatrix U) c (u k) }

lemma rotateC_apply (U : Mat) (z : ComplexPoints n) (k : Fin n) (i : Fin 4) :
    rotateC U n z k i = ∑ j, multiplier i * (U i j : ℂ) * (multiplier j)⁻¹ * z k j := rfl

lemma rotateC_wick (U : Mat) (x : Events n) :
    rotateC U n (wick x) = wick (move U 0 x) := by
  funext k i
  rw [rotateC_apply]
  simp only [wick,move,add_zero,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.mul_sum,mul_assoc,inv_mul_cancel_left₀ (multiplier_ne _)]

def rearrangeC (σ : Equiv.Perm (Fin n)) : ComplexPoints n →L[ℂ] ComplexPoints n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z ∘ σ
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma rearrangeC_wick (σ : Equiv.Perm (Fin n)) (x : Events n) :
    rearrangeC σ (wick x) = wick (rearrange σ x) := rfl

def overlap (U : Mat) (σ : Equiv.Perm (Fin n)) :=
  rotateC U n ⁻¹' tube n ∩ rearrangeC σ ⁻¹' tube n

theorem overlap_open (U : Mat) (σ : Equiv.Perm (Fin n)) : IsOpen (overlap U σ) :=
  ((Forward.domain_open _).preimage (rotateC U n).continuous).inter
    ((Forward.domain_open _).preimage (rearrangeC σ).continuous)

theorem overlap_convex (U : Mat) (σ : Equiv.Perm (Fin n)) : Convex ℝ (overlap U σ) :=
  ((Forward.domain_convex _).linear_preimage ((rotateC U n).toLinearMap.restrictScalars ℝ)).inter
    ((Forward.domain_convex _).linear_preimage ((rearrangeC σ).toLinearMap.restrictScalars ℝ))

lemma wick_overlap {U : Mat} {σ : Equiv.Perm (Fin n)} {x : Events n} :
    wick x ∈ overlap U σ ↔ x ∈ common U σ := by
  simp only [overlap,mem_inter_iff,mem_preimage,rotateC_wick,rearrangeC_wick,
    tube,wick_mem,common]

lemma overlap_project {U : Mat} {σ : Equiv.Perm (Fin n)} {x y : Events n}
    (h : wick x + I • wick y ∈ overlap U σ) : x ∈ common U σ := by
  simp only [overlap,mem_inter_iff,mem_preimage,map_add,map_smul,rotateC_wick,
    rearrangeC_wick] at h
  exact ⟨tube_project h.1,tube_project h.2⟩

theorem overlap_unique {U : Mat} {σ : Equiv.Perm (Fin n)} {G H : ComplexPoints n → ℂ}
    (hg : DifferentiableOn ℂ G (overlap U σ)) (hh : DifferentiableOn ℂ H (overlap U σ))
    (he : ∀ x ∈ common U σ, G (wick x) = H (wick x)) : EqOn G H (overlap U σ) := by
  intro z hz
  obtain ⟨x,y,hxy⟩ := wick_span z
  have hm := overlap_project (hxy.symm ▸ hz : wick x + I • wick y ∈ overlap U σ)
  have hs : ∀ u, ∃ a b, wickMap n a + I • wickMap n b = u := by
    simp_rw [wickMap_apply]
    exact wick_span
  refine Forward.real_form_unique (overlap_open _ _) (overlap_convex _ _) hg hh
    (wickMap n) hs (x := x) (by rw [wickMap_apply]; exact wick_overlap.mpr hm) ?_ hz
  filter_upwards [(common_open _ _).eventually_mem hm] with u hu
  simp only [Function.comp_apply,wickMap_apply,he u hu]

end TensorOS
