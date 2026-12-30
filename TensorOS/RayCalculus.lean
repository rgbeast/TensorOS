module

public import TensorOS.TimeIdentity
public import TensorWightman.ForwardSpectrum

@[expose] public section

/-!
# Distributional calculus using a single complex direction

The real-translation argument is adapted from TensorWightman v1.0.0,
ForwardRates. The assumptions here only apply to a single ray, with
no complex differentiability transverse to it.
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
open MeasureTheory JointVacuum Forward
variable {n : ℕ} {G H : ComplexPoints n → ℂ} {y : RealPoints n} {T : Functional n}

structure OnRay (G : ComplexPoints n → ℂ) (y : RealPoints n) : Prop where
  continuous : ∀ {s : ℝ}, 0 < s → Continuous (fun x => G (point x (s • y)))
  holomorphic : ∀ x, DifferentiableOn ℂ (fun z => G (ray x y z)) Reeh.upper
  polynomial : ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ x, ‖G (point x (t • y))‖ ≤ C * (1 + ‖x‖)^N

namespace OnRay

theorem density (h : OnRay G y) {s : ℝ} (hs : 0 < s) :
    ∃ A : Test n →L[ℂ] ℂ, ∀ f : Test n, A f = ∫ x, G (point x (s • y)) * f x := by
  obtain ⟨C,N,hC,hb⟩ := h.polynomial s s hs le_rfl
  exact ⟨Schwartz.density volume (h.continuous hs) hC.le
    (hb s (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)),fun _ => rfl⟩

theorem smear (h : OnRay G y) (f : Test n) :
    DifferentiableOn ℂ (smearRay G y f) Reeh.upper := by
  refine holomorphic_integral volume (F := fun w x => G (ray x y w) * f x)
    Reeh.open_upper ?_ (fun x => (h.holomorphic x).mul_const _) ?_
  · intro w hw
    simp only [ray_eq]
    exact ((h.continuous hw).comp (continuous_id.add continuous_const)).mul f.continuous
  intro K hK hk
  rcases K.eq_empty_or_nonempty with rfl|hn
  · exact ⟨_,integrable_zero _ _ _,by simp⟩
  obtain ⟨a,ha,hl⟩ := hK.exists_isMinOn hn Complex.continuous_im.continuousOn
  obtain ⟨b,hb,hu⟩ := hK.exists_isMaxOn hn Complex.continuous_im.continuousOn
  have hre : Continuous (fun z : ℂ => z.re • y) := Complex.continuous_re.smul continuous_const
  obtain ⟨C,N,hC,hp⟩ := h.polynomial a.im b.im (hk ha) (hl hb)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hre.continuousOn
  refine ⟨_,(Schwartz.weighted_integrable volume N f).const_mul (C * (1 + |B|)^N),
    fun w hw x => ?_⟩
  simp only [ray_eq]
  apply Schwartz.weighted_majorant (g := fun a => G (point (a + w.re • y) (w.im • y))) _ f x
  intro a
  apply (hp w.im ⟨hl hw,hu hw⟩ _).trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have hw' := (hB w hw).trans (le_abs_self B)
  nlinarith [norm_add_le a (w.re • y),mul_nonneg (abs_nonneg B) (norm_nonneg a)]

theorem derivative (h : OnRay G y) (f : Test n)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (evaluate G y f) (evaluate G y (along y f) s * Complex.I) s := by
  let g := smearRay G y f
  let z := (s:ℂ) * Complex.I
  have hz : z ∈ Reeh.upper := by simpa [z,Reeh.upper]
  have hd := ((h.smear f).differentiableAt (Reeh.open_upper.mem_nhds hz)).hasDerivAt
  obtain ⟨A,hA⟩ := h.density hs
  have he : deriv g z = A (along y f) := by
    have h0 : HasDerivAt g (deriv g z) (z + ↑(0:ℝ)) := by simpa only [Complex.ofReal_zero,add_zero] using! hd
    apply (h0.comp_const_add z (↑(0:ℝ))).comp_ofReal.unique
    apply (rate_at_zero A y f).congr_of_eventuallyEq
    filter_upwards with t
    rw [hA]
    change smearRay G y f (z + t) = _
    rw [smearRay_translate]
    simp [z]
  have hd' : HasDerivAt g (evaluate G y (along y f) s) z := by
    rw [hA] at he
    rw [← show deriv g z = evaluate G y (along y f) s from he]
    exact hd
  have hc := (hd'.comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).mul_const Complex.I)).comp_ofReal
  simpa only [Function.comp_apply,one_mul,g,smear_imaginary] using! hc

end OnRay

end TensorOS
