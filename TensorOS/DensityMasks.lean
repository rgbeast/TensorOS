module

public import TensorOS.LocalInverse

@[expose] public section

/-!
# Combining local Fourier inversions without changing the distribution

Nonnegative masks add. A compact set covered by the positive regions
therefore admits a single mask nonzero throughout that set.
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
open scoped ContDiff
namespace Local
variable {n : ℕ} {W : Form n}

def times (f : Test n) (hf : HasCompactSupport ⇑f) {χ : Events n → ℂ}
    (hs : ContDiff ℝ ∞ χ) : Test n :=
  (hf.mul_right (f' := χ)).toSchwartzMap (f.smooth'.mul hs)

structure Mask (W : Form n) where
  χ : Events n → ℂ
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ x, ∃ t : ℝ, 0 ≤ t ∧ χ x = t
  A : Events n → ℂ
  cont : Continuous A
  identity : ∀ f : Test n, HasCompactSupport ⇑f → ∀ g : Test n,
    (∀ x, g x = f x * χ x) → W g = ∫ x, A x * f x

namespace Mask
variable (a b : Mask W)

def region := {x | a.χ x ≠ 0}

theorem isOpen : IsOpen a.region := isOpen_ne_fun a.smooth.continuous continuous_const

def add : Mask W where
  χ x := a.χ x + b.χ x
  smooth := a.smooth.add b.smooth
  nonneg := by
    intro x
    obtain ⟨r,hr,he⟩ := a.nonneg x
    obtain ⟨s,hs,hf⟩ := b.nonneg x
    exact ⟨r+s,add_nonneg hr hs,by rw [he,hf,Complex.ofReal_add]⟩
  A x := a.A x + b.A x
  cont := a.cont.add b.cont
  identity := by
    intro f hf g he
    have h : g = times f hf a.smooth + times f hf b.smooth := by
      apply SchwartzMap.ext; intro x
      change g x = f x * a.χ x + f x * b.χ x
      rw [he,mul_add]
    have hj (c : Mask W) : Integrable (fun x => c.A x * f x) :=
      (c.cont.mul f.continuous).integrable_of_hasCompactSupport hf.mul_left
    rw [h,map_add,a.identity f hf _ (fun _ => rfl),b.identity f hf _ (fun _ => rfl),
      ← integral_add (hj a) (hj b)]
    exact integral_congr_ae (ae_of_all _ fun _ => (add_mul _ _ _).symm)

instance : Nonempty (Mask W) :=
  ⟨⟨0,contDiff_const,fun _ => ⟨0,le_rfl,(Complex.ofReal_zero).symm⟩,
    0,continuous_const,by
      intro f _ g he
      have ht : g = 0 := SchwartzMap.ext fun x => by simpa using he x
      simp [ht]⟩⟩

lemma directed (W : Form n) : Directed (· ⊆ ·) (region (W := W)) := by
  intro a b
  have h (x) (hx : (a.add b).χ x = 0) : a.χ x = 0 ∧ b.χ x = 0 := by
    obtain ⟨r,hr,he⟩ := a.nonneg x
    obtain ⟨s,hs,hf⟩ := b.nonneg x
    change a.χ x + b.χ x = 0 at hx
    rw [he,hf,← Complex.ofReal_add,Complex.ofReal_eq_zero] at hx
    rw [he,hf,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
    constructor <;> linarith
  exact ⟨a.add b,fun x hx he => hx (h x he).1,fun x hx he => hx (h x he).2⟩

lemma for_compact {K : Set (Events n)} (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ a : Mask W, x ∈ a.region) : ∃ a : Mask W, K ⊆ a.region :=
  hk.elim_directed_cover region isOpen (fun x hx => mem_iUnion.mpr (h x hx)) (directed W)

lemma consistent : EqOn (fun x => a.A x * b.χ x) (fun x => b.A x * a.χ x) (chronological n) := by
  apply recover (chronological_open n) (fun _ => chronological_injective)
    (a.cont.mul b.smooth.continuous).continuousOn (b.cont.mul a.smooth.continuous).continuousOn
  intro f hf _
  let g := times f.val hf a.smooth
  let k := times f.val hf b.smooth
  have hg : HasCompactSupport ⇑g := hf.mul_right
  have hk : HasCompactSupport ⇑k := hf.mul_right
  let u := times g hg b.smooth
  have hb := b.identity g hg u (fun _ => rfl)
  have ha := a.identity k hk u (fun x => mul_right_comm (f.val x) (a.χ x) (b.χ x))
  refine Eq.trans ?_ (Eq.trans (ha.symm.trans hb) ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by change a.A x * b.χ x * f.val x = a.A x * (f.val x * b.χ x); ring
  · apply integral_congr_ae
    exact ae_of_all _ fun x => by change b.A x * (f.val x * a.χ x) = b.A x * a.χ x * f.val x; ring

end Mask
end Local

end TensorOS
