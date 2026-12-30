module

public import LiftSharp

@[expose] public section

/-!
# Two distinct failures at fixed shell growth
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open Aperanton.LorentzForwardTube4D Matrix
open TensorWightman.QFT.Scalar.TimeFirst (Mat)
namespace Lift

/-- The perturbation is real on real tests. It contributes only to the
imaginary part of every reflected quadratic form. -/
def skew (p : ℕ) : Data :=
  fun n a => model p 0 n a + Complex.I • (model p Complex.I n a - model p (-Complex.I) n a)

lemma skew_apply (p : ℕ) (i : Fin n → Index namedRank) (f : CoreTest n) :
    spread (skew p) i f =
      spread (model p 0) i f + Complex.I *
        (spread (model p Complex.I) i f - spread (model p (-Complex.I)) i f) := by
  simp only [spread,skew,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_eq_mul]
  ring

theorem skew_unit (p : ℕ) : UnitValue (spread (skew p)) := by
  intro i f
  rw [skew_apply,model_unit,model_unit,model_unit,sub_self,mul_zero,add_zero]

theorem skew_euclidean (p : ℕ) : Symmetries (spread (skew p)) := by
  constructor
  · intro n i v f g he
    simp only [skew_apply,(model_euclidean p _).translation i v f g he]
  · intro n i U hu f g he
    have aux (z : ℂ) := (model_euclidean p z).rotation i U hu f g he
    simp only [skew_apply,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (tensorEntry (liftMat U) i _) Complex.I,
      ← Finset.mul_sum,aux]
  intro n i σ f g he
  simp only [skew_apply,(model_euclidean p _).symmetry i σ f g he]

theorem skew_real_part (p : ℕ) : RealPart (skew p) := by
  intro N a c
  let q (Y : Data) := ∑ i, ∑ j, conj (c i) * c j * gram (spread Y) (a i) (a j)
  have e : q (skew p) = q (model p 0) + Complex.I * (q (model p Complex.I) -
      q (model p (-Complex.I))) := by
    simp only [q,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [CompactOS.gram,skew_apply]
    ring
  have h (z : ℂ) (hz : -conj z = z) : ∃ b : ℝ, 0 ≤ b ∧ q (model p z) = b :=
    model_positive p hz Finset.univ a c
  obtain ⟨b,hb,h0⟩ := h 0 (by simp)
  obtain ⟨u,_,hu⟩ := h Complex.I (by simp)
  obtain ⟨v,_,hv⟩ := h (-Complex.I) (by simp)
  simp only [← Complex.re_sum]
  change 0 ≤ (q (skew p)).re
  simpa [e,h0,hu,hv] using hb

lemma model_star (p : ℕ) {f : CoreTest n} (hf : ∀ x, (f.val x).im = 0)
    (a : Fin n → Label) (z : ℂ) :
    conj (model p z n a f) = model p (conj z) n a f := by
  simp only [model,LinearMap.smul_apply,smul_eq_mul,map_mul,base_real p hf,map_prod]
  refine congrArg (· * base p n f) (Finset.prod_congr rfl fun i _ => ?_)
  cases a i <;> simp [atom]

lemma skew_real (p : ℕ) (a : Fin n → Label) (f : CoreTest n) (hf : ∀ x, (f.val x).im = 0) :
    (skew p n a f).im = 0 := by
  have e : conj (skew p n a f) = skew p n a f := by
    simp only [skew,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
      map_add,map_sub,map_mul,model_star p hf,map_zero,Complex.conj_I,map_neg,neg_neg]
    ring
  have hi := congrArg Complex.im e
  rw [Complex.conj_im] at hi
  linarith

theorem skew_bare {p : ℕ} (hp : p ≤ 8) : Bare (skew p) := by
  apply (bare_iff _).mpr
  refine ⟨⟨skew_unit p,skew_euclidean p,controlled hp ?_,skew_real p⟩,skew_real_part p⟩
  intro n _ a f
  simp only [skew,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (add_le_add (domination p (by simp) a f) (norm_sub_le ..)).trans
  linarith [domination p (z := Complex.I) (by simp) a f,
    domination p (z := -Complex.I) (by simp) a f]

theorem skew_excluded (p : ℕ) : ¬ Realized (skew p) := by
  intro h
  have he : (-2 : ℂ) = 0 := by
    refine zero_mixed (p := p) h ?_ ?_
    · intro f
      simp only [skew,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,pure_read]
      simp
    intro f
    simp only [skew,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      mixed_read,smul_eq_mul]
    linear_combination (2 * base p 2 f) * Complex.I_mul_I
  norm_num at he

theorem weak_is_strict {p : ℕ} (hp : p ≤ 8) :
    Bare (skew p) ∧ ¬ CompactOS.Positive (spread (skew p)) :=
  ⟨skew_bare hp,fun h => skew_excluded p ((range_iff _).mpr ⟨skew_bare hp,h⟩)⟩

end Lift

#print axioms Lift.skew_real_part
#print axioms Lift.skew_bare
#print axioms Lift.skew_excluded
#print axioms Lift.weak_is_strict

end AperantonAudit
