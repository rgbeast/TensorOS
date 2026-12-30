module

public import TensorOS.CoreReconstruction
public import TensorOS.Reality

@[expose] public section

/-!
# Reflected conjugation on compact Euclidean data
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
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {P Q : Data r}

def mirror (n : ℕ) : CoreTest n →ₗ⋆[ℂ] CoreTest n where
  toFun f := by
    let u : Test n := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      (JointVacuum.changeVariables (JointVacuum.onEach reflect n) f.val)
    let e := (JointVacuum.onEach reflect n).toHomeomorph
    have hu (x : Events n) : u x = conj (f.val (e x)) := rfl
    have hs : tsupport ⇑u ⊆ tsupport (f.val ∘ e) := by
      apply closure_mono
      intro x hx h
      change f.val (e x) = 0 at h
      exact hx (by rw [hu,h,map_zero])
    refine ⟨u,(f.property.1.comp_homeomorph e).of_isClosed_subset
      (isClosed_tsupport _) hs,?_⟩
    intro x hx
    have h : Injective (theta x) :=
      f.property.2 (tsupport_comp_subset_preimage f.val e.continuous (hs hx))
    exact h.of_comp
  map_add' f g := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    exact map_add (starRingEnd ℂ) (f.val (theta x)) (g.val (theta x))
  map_smul' c f := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    exact map_mul (starRingEnd ℂ) c (f.val (theta x))

lemma mirror_apply (f : CoreTest n) (x : Events n) :
    (mirror n f).val x = conj (f.val (theta x)) := rfl

lemma mirror_mirror (f : CoreTest n) : mirror n (mirror n f) = f := by
  apply Subtype.ext
  exact SchwartzMap.ext fun x => by rw [mirror_apply,mirror_apply,theta_twice,starRingEnd_self_apply]

theorem mirror_integral (f : CoreTest n) :
    (∫ x, ‖(mirror n f).val x‖) = ∫ x, ‖f.val x‖ := by
  simp only [mirror_apply,Complex.norm_conj]
  exact (theta_volume n).integral_comp
    (JointVacuum.onEach reflect n).toHomeomorph.measurableEmbedding fun x => ‖f.val x‖

lemma reflect_norm (x : Point) : ‖reflect x‖ = ‖x‖ := by
  simp only [Pi.norm_def]
  congr 2
  funext j
  by_cases hj : j = 0 <;> simp [reflect,hj]

lemma theta_norm (x : Events n) : ‖theta x‖ = ‖x‖ := by
  simp only [Pi.norm_def]
  congr 2
  funext j
  apply NNReal.eq
  exact reflect_norm (x j)

lemma mirror_shell {δ R : ℝ} {f : CoreTest n} (h : InShell (includeTest n f) δ R) :
    InShell (includeTest n (mirror n f)) δ R := by
  intro x hx
  rw [includeTest_val,mirror_apply] at hx
  have he := h (theta x) fun e => hx (by rw [← includeTest_val f,e,map_zero])
  refine ⟨⟨he.1.pos,he.1.le_one,?_⟩,by simpa [theta_norm] using he.2⟩
  intro j k hjk
  simpa only [theta,Function.comp_apply,← map_sub,reflect_norm] using he.1.pair j k hjk

def dual (P : Data r) : Data r :=
  fun {n} i => {
    toFun f := parity i * conj (P i (mirror n f))
    map_add' f g := by rw [map_add,map_add,map_add,mul_add]
    map_smul' c f := by
      simp only [map_smulₛₗ,smul_eq_mul,RingHom.id_apply,map_mul,starRingEnd_self_apply]
      ring }

lemma dual_apply (P : Data r) (i : Fin n → Index r) (f : CoreTest n) :
    dual P i f = parity i * conj (P i (mirror n f)) := rfl

theorem dual_dual (P : Data r) : @Eq (Data r) (dual (dual P)) P := by
  funext n i
  apply LinearMap.ext
  intro f
  rw [dual_apply,dual_apply,mirror_mirror,map_mul,parity_conj,starRingEnd_self_apply,← mul_assoc,
    parity_sq,one_mul]

def hermitianPart (P : Data r) : Data r :=
  fun {_} i => (2:ℂ)⁻¹ • (P i + dual P i)

lemma part_apply (P : Data r) (i : Fin n → Index r) (f : CoreTest n) :
    hermitianPart P i f = (P i f + dual P i f)/2 := by
  change (2:ℂ)⁻¹ * (P i f + dual P i f) = _
  ring

lemma dual_part (P : Data r) : @Eq (Data r) (dual (hermitianPart P)) (hermitianPart P) := by
  funext n i
  apply LinearMap.ext
  intro f
  rw [dual_apply,part_apply,part_apply,dual_apply,dual_apply,mirror_mirror,map_div₀,map_ofNat,
    map_add,map_mul,parity_conj,starRingEnd_self_apply]
  rw [mul_div_assoc',mul_add,← mul_assoc (parity i) (parity i),parity_sq]
  ring

end TensorOS.CompactOS
