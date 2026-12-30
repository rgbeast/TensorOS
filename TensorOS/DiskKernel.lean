module

public import TensorOS.DiskVectors

@[expose] public section

/-!
# Extending mixed Gram identities from a real sequence to the entire disk
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate NNReal
open TensorWightman.QFT

namespace TensorOS
namespace DiskGram
open Metric Newton
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v u : ℕ → H} {K : ℂ → ℂ → ℂ} {z w : ℂ}

lemma reflect {g : ℂ → ℂ} (h : DifferentiableOn ℂ g disk)
    (hr : ∀ j, conj (g (a j)) = g (a j)) (hz : z ∈ disk) :
    g (conj z) = conj (g z) := by
  have hd : DifferentiableOn ℂ (conj ∘ g ∘ conj) disk := by
    intro u hu
    have ht := (h.differentiableAt (isOpen_ball.mem_nhds (conjugate hu))).conj_conj
    rw [starRingEnd_self_apply] at ht
    exact ht.differentiableWithinAt
  have he := identity h hd (fun j => by simpa [a] using (hr j).symm) (conjugate hz)
  simpa using he

theorem Regular.mixed [CompleteSpace H] (h : Regular K) (hv : Bounded v) (hu : Bounded u)
    (he : ∀ j k, ⟪v j,u k⟫_ℂ = K (a j) (a k)) (hw : w ∈ disk) (hz : z ∈ disk) :
    ⟪series v w,series u z⟫_ℂ = K (conj w) z := by
  have hf (j : ℕ) : ⟪v j,series u z⟫_ℂ = K (a j) z :=
    identity (hu.right_test (v j)) (h.second _ (a_mem j))
      (fun k => by rw [sample,he]) hz
  have ha := identity (hv.left_test (series u z)) (h.first _ hz)
    (fun j => by rw [show conj (a j) = a j by simp [a],sample,hf]) (conjugate hw)
  simpa only [starRingEnd_self_apply] using ha

theorem Regular.gram [CompleteSpace H] (h : Regular K)
    (he : ∀ j k, ⟪v j,v k⟫_ℂ = K (a j) (a k)) (hw : w ∈ disk) (hz : z ∈ disk) :
    ⟪series v w,series v z⟫_ℂ = K (conj w) z :=
  h.mixed (h.bounded he) (h.bounded he) he hw hz

end DiskGram

end TensorOS
