module

public import TensorOS.SeparateTimes

@[expose] public section

/-!
# Equivalence of the two common formulations of reflection positivity

The forward direction uses the empty packet, translation and symmetry,
then extends by continuity through equal times. The reduction of the
complex positive form to the real-part condition and E0 reality does
not require clustering.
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

lemma parity_permute (i : Fin n → Index r) (σ : Equiv.Perm (Fin n)) :
    parity (i ∘ σ) = parity i :=
  Equiv.prod_comp σ (fun k => ∏ l, signIndex ((i k).2 l))

namespace FullDensity
variable {D : Schwinger r}

lemma reality_ordered (h : FullDensity S D) (et : E1a S) (e : E2 S) (e₃ : E3 S)
    (i : Fin n → Index r) (hx : x ∈ chronological n) :
    conj (D i x) = parity i * D i (theta x) := by
  let a := time (‖x‖+1)
  have hh := h.reality_positive e e₃ i (to_positive hx)
  have he : theta (move 1 a x) = move 1 (reflect a) (theta x) := by
    rw [move_one,move_one]
    funext k
    exact map_add reflect _ _
  have hc := chronological_injective hx
  rw [h.translate et a i hc,he,h.translate et (reflect a) i (theta_clear n hc)] at hh
  exact hh

theorem reality_trace (h : FullDensity S D) (et : E1a S) (e : E2 S) (e₃ : E3 S)
    (i : Fin n → Index r) (hx : Injective x) :
    conj (D i x) = parity i * D i (theta x) := by
  have hc := (h.moderate i).continuous
  have hd : ContinuousOn (fun y => parity i * D i (theta y)) (clear n) :=
    continuousOn_const.mul (hc.comp (theta_cont n).continuousOn (theta_clear n))
  refine eq_of_times (Complex.continuous_conj.comp_continuousOn hc) hd ?_ hx
  intro y hy
  obtain ⟨σ,hs⟩ := hy.order
  have hh := h.reality_ordered et e e₃ (i ∘ σ) hs
  have hu : Injective y := fun _ _ he => hy (congrFun he 0)
  rw [parity_permute,h.permuted e₃ σ i hu,
    show theta (rearrange σ y) = rearrange σ (theta y) from rfl,
    h.permuted e₃ σ i (theta_clear _ hu)] at hh
  exact hh

theorem reality (h : FullDensity S D) (et : E1a S) (e : E2 S) (e₃ : E3 S) : Reality S := by
  intro n i f g hg
  rw [h.pair,h.pair,← integral_conj,← integral_const_mul]
  conv_rhs => rw [← theta_integral]
  apply integral_congr_ae
  filter_upwards with y
  rw [hg,theta_twice,map_mul,← mul_assoc]
  by_cases hy : Injective y
  · rw [h.reality_trace et e e₃ i hy]
  · simp [flat_value f (not_not.mp (mt off_diagonals.mp hy))]

end FullDensity

theorem WickPair.reality_trace (h : WickPair S F) (et : E1a S) (e : E2 S) (s : E3 S)
    (i : Fin n → Index r) (hx : Injective x) :
    conj (euclideanTrace F i x) = parity i * euclideanTrace F i (theta x) :=
  h.density.reality_trace et e s i hx

theorem WickPair.reality (h : WickPair S F) (et : E1a S) (e : E2 S) (s : E3 S) :
    Reality S :=
  h.density.reality et e s

theorem E2.reality (e : E2 S) (u : Normalized S) (h : E1 S) (s : E3 S) : Reality S :=
  (e.full_density u h s).reality h.translation e s

theorem reflection_iff (u : Normalized S) (h : E1 S) (e₃ : E3 S) :
    E2 S ↔ Reality S ∧ RealE2 S :=
  ⟨fun e => ⟨e.reality u h e₃,e.real⟩,fun ⟨hr,hp⟩ => hp.matrix hr e₃⟩

end TensorOS
