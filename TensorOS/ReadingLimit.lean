module

public import TensorOS.RealProbes

@[expose] public section

/-!
# Measuring a continued squared norm by real reflection tests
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
namespace Sampling
open Metric
open MeasureTheory
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {n m : ℕ} {x : Events n} {y : Events m} {δ : ℝ}
open PositiveClock Sites
variable {z : Fin n → ℂ} (i : Fin n → Index r) (x : Events n) (p : Chart z)

theorem limit (h : OrderedDensity S A) (et : E1 S) (e : E2 S) :
    Tendsto (reading i x p S) atTop (𝓝 (‖ket i x e z‖^2)) := by
  obtain ⟨C,hc,hb⟩ := error i x p h et e
  have hv := (regular i i x x p p h et.translation e).bounded
    (nodes_inner i i x x p p h et.translation e)
  have ht := DiskGram.stable_limit (hv.value p.inside) hc hb
  have hh := (Complex.continuous_re.tendsto _).comp ht
  rw [ket_eq i x h et.translation e p]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hh
  exact hh.congr' (Eventually.of_forall fun N => (reading_eq i x p S N).symm)

theorem diagonal_limit (h : OrderedDensity S A) (et : E1 S) (e : E2 S) :
    Tendsto (reading i x p S) atTop
      (𝓝 ‖Chronos.extension A (joined i i) (joined x x) (pair (conj ∘ z) z)‖) := by
  have hz : z ∈ window n := p.endpoint ▸ p.contained _ (ball_subset_closedBall p.inside)
  rw [← norm_sq h et.translation e i x hz]
  exact limit i x p h et e

end Sampling

end TensorOS
