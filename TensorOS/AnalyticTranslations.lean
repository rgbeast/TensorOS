module

public import TensorOS.AnalyticSymmetry

@[expose] public section

/-!
# All common complex translations on the extended domain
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
open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F H : AnalyticData.Family r} {B : ComponentData.Kernels r}
variable {x : Events n} {z : ComplexPoints n}
open Wightman.Multiplet (multiplier)

namespace Separated

def wickShift (a : Point) : Shift := fun j => multiplier j * (a j : ℂ)

lemma shift_wick (a : Point) (x : Events n) :
    shift (wickShift a) (wick x) = wick (move 1 a x) := by
  funext k j
  simp [shift,wick,wickShift,move,mul_add]

lemma shift_span (t : Shift) : ∃ a b, wickShift a + Complex.I • wickShift b = t := by
  obtain ⟨x,y,he⟩ := wick_span (fun _ : Fin 1 => t)
  exact ⟨x 0,y 0,congrFun he 0⟩

lemma shift_scale (s : ℝ) (a : Point) : (s:ℂ) • wickShift a = wickShift (s • a) := by
  funext k
  simp only [Pi.smul_apply,wickShift,smul_eq_mul,Complex.ofReal_mul]
  ring

lemma diff_shift (t : Shift) : Differentiable ℂ (shift (n := n) t) :=
  differentiable_id.add (differentiable_const (fun _ : Fin n => t))

end Separated

namespace WickPair

lemma shift_real (h : WickPair S F) (e : E1a S) (a : Point) (i : Fin n → Index r)
    (hz : z ∈ rotated n) : F i (shift (wickShift a) z) = F i z := by
  have hd := (h.analytic i).differentiableOn
  apply rotated_unique (hd.comp (diff_shift _).differentiableOn
    (fun _ hw => shift_mem (wickShift a) hw)) hd _ hz
  intro x hx
  rw [Function.comp_apply,shift_wick]
  exact mul_left_cancel₀ (factors_ne i) (h.density.translate e a i hx)

lemma shift_line (h : WickPair S F) (e : E1a S) (a : Point) (i : Fin n → Index r)
    (hz : z ∈ rotated n) (u : ℂ) : F i (shift (u • wickShift a) z) = F i z := by
  have hd : Differentiable ℂ (fun w : ℂ => shift (w • wickShift a) z) :=
    differentiable_pi.mpr fun k =>
      (differentiable_const (z k)).add (differentiable_id.smul_const (wickShift a))
  have hh : Differentiable ℂ (F i ∘ (fun w : ℂ => shift (w • wickShift a) z)) :=
    fun w => ((h.analytic i _ (shift_mem _ hz)).differentiableAt).comp w (hd w)
  apply real_identity hh _ u
  intro t
  rw [Function.comp_apply,shift_scale,h.shift_real e _ i hz]

theorem translation (h : WickPair S F) (e : E1a S) (t : Shift) (i : Fin n → Index r)
    (hz : z ∈ rotated n) : F i (shift t z) = F i z := by
  obtain ⟨a,b,rfl⟩ := shift_span t
  have he : shift (wickShift a + Complex.I • wickShift b) z =
      shift (Complex.I • wickShift b) (shift (wickShift a) z) :=
    funext fun _ => (add_assoc ..).symm
  rw [he,h.shift_line e b i (shift_mem _ hz),h.shift_real e a i hz]

end WickPair

end TensorOS
