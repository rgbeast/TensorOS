module

public import TensorOS.ScanForms
public import TensorOS.QuadraticRecovery

@[expose] public section

/-!
# The Wick correspondence preserves every finite relation between words
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.CompactOS

open MeasureTheory Separated
open JointVacuum (Functional relative)
open ComponentData (Kernels)
variable {n : ℕ} {I : Type} {r : I → ℕ} {L K : CoreForm n} {T U : Functional n}
  {S : Distributions r} {B : Kernels r}

/-- A component relation with the phase absorbed into the functional.
There is no common field type in this definition. -/
structure Link (L : CoreForm n) (T : Functional n) : Prop where
  regular : Scan.Regular L
  supported : Forward.Supported (afterFirst n) T
  ordered : ∀ f : CoreTest n, tsupport ⇑f.val ⊆ chronological n →
    L f = ∫ x, Forward.kernel (afterFirst n) T (wick x) * f.val x

namespace Link

lemma continuous (T : Functional n) :
    ContinuousOn (fun x => Forward.kernel (afterFirst n) T (wick x)) (chronological n) :=
  (Forward.kernel_holomorphic _ _).continuousOn.comp (wick_continuous _).continuousOn
    (fun _ hx => wick_mem.mpr hx)

lemma relative_scale (a : ℂ) (T : Functional n) (f : RawTest n) :
    relative (a • T) f = a * relative T f := rfl

lemma kernel_scale (a : ℂ) (T : Functional n) (z : ComplexPoints n) :
    Forward.kernel (afterFirst n) (a • T) z = a * Forward.kernel (afterFirst n) T z :=
  relative_scale _ _ _

theorem of_boundary (b : FullBoundary S B) (h : Basic S) (i : Fin n → Index r) :
    Link (restrict S i) (factors i • B i) := by
  obtain ⟨F,w,u⟩ := b.ordered
  refine ⟨Scan.from_basic h i,?_,?_⟩
  · intro f hf hg
    rw [relative_scale,(u i).supported f hf hg,mul_zero]
  intro f hf
  refine Eq.trans (w i (includeTest n f) f.property.1 hf) ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [euclideanTrace,includeTest_val,kernel_scale]
  by_cases hx : f.val x = 0
  · simp [hx]
  exact congrArg (fun z => factors i * z * f.val x) ((u i).agrees
    (wick_mem.mpr (hf (subset_tsupport _ hx))))

variable {J : Type} [Fintype J]

lemma relative_mix (V : J → Functional n) (c : J → ℂ) (f : RawTest n) :
    relative (∑ j, c j • V j) f = ∑ j, c j * relative (V j) f := by
  simp only [relative,ContinuousLinearMap.comp_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

theorem mix {P : J → CoreForm n} {V : J → Functional n} (h : ∀ j, Link (P j) (V j)) (c : J → ℂ) :
    Link (∑ j, c j • P j) (∑ j, c j • V j) := by
  refine ⟨Scan.mixture P (fun j => (h j).regular) c,?_,?_⟩
  · intro f hf hg
    rw [relative_mix]
    exact Finset.sum_eq_zero fun j _ => by rw [(h j).supported f hf hg,mul_zero]
  intro f hf
  have hi (j : J) (_ : j ∈ Finset.univ) := (pairing_integrable (chronological_open _)
    (continuous (V j)) f.property.1 hf).const_mul (c j)
  have he (x : Events n) : Forward.kernel (afterFirst n) (∑ j, c j • V j) (wick x) =
      ∑ j, c j * Forward.kernel (afterFirst n) (V j) (wick x) :=
    relative_mix V c _
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,(h j).ordered f hf]

theorem zero : Link (0 : CoreForm n) 0 := by
  refine ⟨⟨fun _ => 0,fun _ _ => analyticAt_const,by simp⟩,fun _ _ _ => rfl,?_⟩
  intro f _
  change (0 : ℂ) = ∫ _x, (0:ℂ) * f.val _x
  simp

theorem eq_iff (h : Link L T) (k : Link K U) : L = K ↔ T = U := by
  constructor
  · intro e
    have he : EqOn (Forward.kernel (afterFirst n) T) (Forward.kernel (afterFirst n) U) (tube n) := by
      apply wick_unique (Forward.kernel_holomorphic _ _) (Forward.kernel_holomorphic _ _)
      have hw : EqOn (fun x => Forward.kernel (afterFirst n) T (wick x))
          (fun x => Forward.kernel (afterFirst n) U (wick x)) (chronological n) := by
        refine recover (chronological_open _) (fun _ => chronological_injective)
          (continuous T) (continuous U) ?_
        intro f hc hs
        let y : CoreTest n := ⟨f.val,hc,fun _ ht => chronological_injective (hs ht)⟩
        exact (h.ordered y hs).symm.trans ((congrArg (fun Z : CoreForm n => Z y) e).trans
          (k.ordered y hs))
      exact fun _ hx => hw hx
    exact (h.supported.full_boundary.congr he).unique k.supported.full_boundary
  rintro rfl
  refine Scan.form_ext h.regular k.regular (origin n) fun s => ?_
  have hs : tsupport ⇑(Scan.test s).val ⊆ chronological n := fun _ hy => (s.support hy).1
  rw [h.ordered _ hs,k.ordered _ hs]

theorem relations {P : J → CoreForm n} {V : J → Functional n}
    (h : ∀ j, Link (P j) (V j)) (c : J → ℂ) :
    (∑ j, c j • P j) = 0 ↔ (∑ j, c j • V j) = 0 := (mix h c).eq_iff zero

end Link

end TensorOS.CompactOS
