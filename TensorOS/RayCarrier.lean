module

public import TensorOS.RayCalculus

@[expose] public section

/-!
# One complex ray gives one spectral half-space

The tilt argument is adapted from TensorWightman v1.0.0, TiltStrip
and SpectralHalfspace. No ambient holomorphic extension is required.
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
open Tilt (tilt down Strict)
namespace OnRay

variable {φ : RawTest n}

theorem scaled (h : OnRay G y) {b : ℝ} (hb : 0 < b) : OnRay G (b • y) := by
  refine ⟨fun {s} hs => ?_,fun x => ?_,fun a c ha he => ?_⟩
  · rw [smul_smul]
    exact h.continuous (mul_pos hs hb)
  · have hm : MapsTo (fun z : ℂ => z*b) Reeh.upper Reeh.upper := by
      intro z hz
      change 0 < (z*b).im
      simpa using! mul_pos (show 0 < z.im from hz) hb
    apply ((h.holomorphic x).comp (differentiable_id.mul_const _).differentiableOn hm).congr
    intro z _
    simp [ray_eq,smul_smul]
  obtain ⟨C,N,hp,hh⟩ := h.polynomial (a*b) (c*b) (mul_pos ha hb)
    (mul_le_mul_of_nonneg_right he hb.le)
  refine ⟨C,N,hp,fun t ht => ?_⟩
  rw [smul_smul]
  exact hh _ ⟨mul_le_mul_of_nonneg_right ht.1 hb.le,mul_le_mul_of_nonneg_right ht.2 hb.le⟩

theorem strip (h : OnRay G y)
    (hp : Strict (Forward.phase n y) φ) {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {t : ℝ}
    (ht : -s < t) (ht' : t < a) :
    evaluate G y (fromSuffix n (Tilt.tilt (Forward.phase n y) φ (down a))) (s+t) =
      evaluate G y (fromSuffix n (Tilt.tilt (Forward.phase n y) φ (down (a-t)))) s := by
  let f := fromSuffix n (Tilt.tilt (Forward.phase n y) φ (down a))
  obtain ⟨A,hA⟩ := h.density hs
  let W := A.comp (fromSuffix n)
  let g := fun z : ℂ => smearRay G y f (z + s * Complex.I)
  let u := fun z : ℂ => W (Tilt.tilt (Forward.phase n y) φ (z + down a))
  have hg : DifferentiableOn ℂ g {z : ℂ | -s < z.im} := by
    apply (h.smear f).comp (differentiable_id.add_const _).differentiableOn
    intro z hz
    change 0 < (z + s * Complex.I).im
    simpa using! neg_lt_iff_pos_add.mp (show -s < z.im from hz)
  have hu : DifferentiableOn ℂ u {z : ℂ | z.im < a} := by
    intro z hz
    have he : (z + down a).im < 0 := by
      rw [Complex.add_im,Tilt.down_im,← sub_eq_add_neg]
      exact sub_neg.mpr hz
    have hd := (hp.analytic W he).differentiableAt
    exact (hd.comp z (differentiableAt_id.add_const (down a))).differentiableWithinAt
  have e (r : ℝ) : g r = u r := by
    dsimp only [g,u,f,W,ContinuousLinearMap.comp_apply]
    rw [smear_translate_real,suffix_tilt hp ha,hA]
    rfl
  have hk := strip_eq hs ha hg hu e (z := t * Complex.I) (by simpa) (by simpa)
  have et : (t:ℂ) * Complex.I + s * Complex.I = ((s+t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_add,add_mul,add_comm]
  have ea : (t:ℂ) * Complex.I + down a = down (a-t) := by
    rw [down,down,Complex.ofReal_sub]
    ring
  dsimp only [g,u,W,ContinuousLinearMap.comp_apply] at hk
  rw [et,ea,smear_imaginary,hA] at hk
  exact hk

theorem slide (h : OnRay G y)
    (hp : Strict (Forward.phase n y) φ) {s a : ℝ} (hs : 0 < s) (ha : 1 ≤ a) :
    evaluate G y (fromSuffix n (Tilt.tilt (Forward.phase n y) φ (down a))) (s+(a-1)) =
      evaluate G y (fromSuffix n (Tilt.tilt (Forward.phase n y) φ (-Complex.I))) s := by
  have e := h.strip hp hs (zero_lt_one.trans_le ha) (t := a-1) (by linarith) (by linarith)
  simpa only [sub_sub_cancel,Tilt.down,Complex.ofReal_one,one_mul] using! e

theorem vanish (hg : OnRay G y) (h : FarBound G y)
    (hp : Strict (Forward.phase n y) φ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    evaluate G y (fromSuffix n φ) s = 0 := by
  obtain ⟨g,hg',rfl⟩ := hp.undo
  obtain ⟨p,hp,C,N,hb⟩ := h.smeared
  have ht : Tendsto (fun t : ℝ => C *
      p (((t^N : ℝ) : ℂ) • fromSuffix n (Tilt.tilt (Forward.phase n y) g (down t)))) atTop (𝓝 0) := by
    have hd := (hp.tendsto _).comp (((fromSuffix n).continuous.tendsto _).comp (hg'.decay N))
    simpa only [Function.comp_def,_root_.map_smul,map_zero,mul_zero] using! hd.const_mul C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  have hu : 1 ≤ t := by linarith
  rw [← hg.slide hg' hs hu]
  exact hb t hu _ (by linarith) (by linarith) _

theorem halfspace (h : OnRay G y) (hf : FarBound G y) (ht : FullTrace G y T) :
    Carriers.OnCompact (Forward.halfspace y) (relative T) := by
  intro f hc hz
  obtain ⟨_,hb,hs⟩ := strict_scale hc hz
  have hb0 := zero_lt_one.trans_le hb
  have e := ht.scaled hb0 (fromSuffix n f)
  rw [suffix_read] at e
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr'
    (BoundaryPowers.small_heights.mono fun _ h' =>
      ((h.scaled hb0).vanish (hf.scaled hb) hs h'.1 h'.2).symm))

end OnRay

end TensorOS
