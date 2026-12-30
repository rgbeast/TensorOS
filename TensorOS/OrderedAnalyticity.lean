module

public import TensorOS.TiltedSlices

@[expose] public section

/-!
# Real analyticity in all event variables from E0, E1, E2 and normalization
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
open Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}

theorem OrderedDensity.real_analytic (h : OrderedDensity S A) (e : E1 S) (p : E2 S)
    (i : Fin n → Index r) : AnalyticOnNhd ℝ (A i) (chronological n) := by
  intro x hx
  obtain ⟨w,R,hw⟩ := exists_patch hx
  let q := slope w R
  have ht (l : Fin 4) : move (View.turn q l) 0 x ∈ chronological n := by
    intro a b hab
    change move (View.turn q l) 0 x a 0 < move (View.turn q l) 0 x b 0
    exact (lt_add_of_pos_right _ (by have := hw.width; positivity : 0 < 14*w)).trans_le (hw.rotated_gaps l _ a b hab)
  have hh : ContinuousAt (fun t => A i (View.localPoint x q t)) 0 :=
    ((h.continuous _).continuousAt ((chronological_open _).mem_nhds
      (show View.localPoint x q 0 ∈ chronological n by simpa [View.localPoint]))).comp
      (f := View.localPoint x q) (View.local_cont x q).continuousAt
  have hs : ∀ k, Cross.Slice (fun t => A i (View.localPoint x q t)) k :=
    fun k => View.slice (h.covariant e) (G := Chronos.extension A)
      (fun j => Chronos.qualitative h e.translation p j) hx (ht k.2) i k.1
  obtain ⟨L,ha⟩ := Cross.axes_of_slices hh hs
  exact Cross.analytic_of_axes (View.synth q n) (View.read q n)
    (View.synth_read hw.slope_pos hw.slope_le) ha

theorem E2.real_analytic (p : E2 S) (u : Normalized S) (e : E1 S)
    (i : Fin n → Index r) : AnalyticOnNhd ℝ (recovered S i) (chronological n) :=
  (p.ordered u e).real_analytic e p i

end TensorOS
