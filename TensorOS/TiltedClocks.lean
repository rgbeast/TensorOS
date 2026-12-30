module

public import TensorOS.TemporalTrace
public import TensorOS.TimeBasis
public import TensorOS.LocalAxes

@[expose] public section

/-!
# A single complex time shift in each of the local real coordinates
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
open Sites
namespace View
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
  {q : ℝ} {x : Events n} {k : Fin n} {l : Fin 4}

def localPoint (x : Events n) (q : ℝ) (t : Slots n → ℝ) := x + synth q n t

def rotated (x : Events n) (q : ℝ) (l : Fin 4) (t : Slots n → ℝ) :=
  move (turn q l) 0 (localPoint x q t)

def complexTime (y : Events n) (k : Fin n) (z : ℂ) (j : Fin n) :=
  (y j 0:ℂ) + if j = k then z else 0

def realTime (y : Events n) (k : Fin n) (s : ℝ) (j : Fin n) :=
  y j 0 + Cross.axis k s j

lemma local_cont (x : Events n) (q : ℝ) : Continuous (localPoint x q) :=
  continuous_const.add (synth q n).continuous

lemma rotated_cont (x : Events n) (q : ℝ) (l : Fin 4) : Continuous (rotated x q l) :=
  (contDiff_move _ _).continuous.comp (local_cont x q)

lemma clocks_cont (k : Fin n) :
    Continuous (fun p : Events n × ℂ => complexTime p.1 k p.2) := by
  apply continuous_pi
  intro j
  by_cases he : j = k <;> simp only [complexTime,he,ite_true,ite_false] <;> fun_prop

lemma clocks_diff (y : Events n) (k : Fin n) : Differentiable ℂ (complexTime y k) := by
  apply differentiable_pi.mpr
  intro j
  by_cases he : j = k <;> simp only [complexTime,he,ite_true,ite_false] <;> fun_prop

lemma charts_cont (x : Events n) (q : ℝ) (k : Fin n) (l : Fin 4) :
    Continuous (fun p : (Slots n → ℝ) × ℂ =>
      (rotated x q l p.1,complexTime (rotated x q l p.1) k p.2)) := by
  have hc := (rotated_cont x q l).comp
    (continuous_fst (Y := ℂ) (X := (Slots n → ℝ)))
  exact hc.prodMk ((clocks_cont k).comp (hc.prodMk continuous_snd))

lemma clocks_real (y : Events n) (k : Fin n) (s : ℝ) :
    complexTime y k s = Newton.asComplex (realTime y k s) := by
  funext j
  by_cases h : j = k <;> simp [complexTime,realTime,Cross.axis,Newton.asComplex,h]

lemma clocks_zero (h : move (turn q l) 0 x ∈ chronological n) (k : Fin n) :
    complexTime (rotated x q l 0) k 0 ∈ Chronos.tube n := by
  have he : complexTime (rotated x q l 0) k 0 =
      Newton.asComplex (fun j => move (turn q l) 0 x j 0) := by
    funext j; simp [complexTime,rotated,localPoint,Newton.asComplex]
  rw [he,Chronos.real_tube]
  exact h

lemma clocks_near (h : move (turn q l) 0 x ∈ chronological n) (k : Fin n) :
    ∀ᶠ p : (Slots n → ℝ) × ℂ in 𝓝 (0,0),
      complexTime (rotated x q l p.1) k p.2 ∈ Chronos.tube n :=
  (charts_cont x q k l).snd.continuousAt.eventually
    ((Chronos.tube_open _).mem_nhds (clocks_zero h k))

lemma recover_rotated (x : Events n) (q : ℝ) (k : Fin n) (l : Fin 4)
    (t : Slots n → ℝ) (s : ℝ) :
    config (rotated x q l t) (realTime (rotated x q l t) k s) =
      move (turn q l) 0 (localPoint x q (t + Cross.axis (k,l) s)) := by
  rw [localPoint,map_add,← add_assoc]
  funext j
  rw [move_axis]
  unfold config rotated realTime spatial localPoint
  rw [time_add]
  abel

end View

end TensorOS
