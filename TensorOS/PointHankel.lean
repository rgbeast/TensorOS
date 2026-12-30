module

public import TensorOS.PointGap

@[expose] public section

/-!
# Reflection positivity and contraction after removal of the smearing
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
open scoped InnerProductSpace NNReal
open Reconstruction (MatrixPositive)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}

theorem OrderedDensity.hankel_positive (h : OrderedDensity S A) (et : E1a S)
    (e : E2 S) : MatrixPositive (shiftedGram (pointGap A)) := by
  let v := fun p : Word r × ℝ≥0 => e.state (p.1.later p.2 p.2.property)
  apply matrix_of_vectors v
  intro p q
  exact (e.point_inner h _ _).trans
    (pointGap_combine h et p.1 q.1 p.2.property q.2.property).symm

lemma E2.gap_diagonal (e : E2 S) (et : E1a S) (p : Packet r) {t : ℝ} (ht : 0 < t) :
    ‖gap S p p t‖ ≤ (reflectedForm S p p).re := by
  have hi := e.one_gap et p p
  have he : 0 ≤ (reflectedForm S p p).re := by
    rw [← e.gram]
    exact inner_self_nonneg (𝕜 := ℂ)
  rw [← hi.2.1 _ ht]
  refine (hi.2.2 _ (show (t:ℂ) ∈ right from ht)).trans_eq ?_
  exact Real.mul_self_sqrt he

theorem OrderedDensity.contract (h : OrderedDensity S A) (et : E1a S)
    (e : E2 S) (a : Word r) {t : ℝ} (ht : 0 < t) :
    ‖pointGap A a a t‖ ≤ (pointForm A a a).re := by
  let p := a.approximation
  have h₁ := (h.gap_limit p p ht.le).norm
  have h₂ := Complex.continuous_re.continuousAt.tendsto.comp
    ((h.form_limit p p).comp tendsto_atTop_diagonal)
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun j =>
    e.gap_diagonal et (p.packet j) ht)

theorem OrderedDensity.hankel (h : OrderedDensity S A) (et : E1a S)
    (e : E2 S) : ReflectionKernel (pointGap A) where
  positive := h.hankel_positive et e
  continuous a := pointGap_continuous h a a
  growth a t ht := by
    refine ⟨(pointForm A a a).re,0,fun n hn => ?_⟩
    rw [pow_zero,mul_one]
    exact (Complex.re_le_norm _).trans (h.contract et e a (by positivity))

end TensorOS
