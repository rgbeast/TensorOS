module

public import TensorOS.PointGeometry
public import TensorOS.PointCriterion

@[expose] public section

/-!
# Equivalence between point data and basic distribution hierarchies
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.PointOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

/-- The constants and powers of `regular` are completely independent
at each arity. Regularity only requires continuity away from collisions. -/
structure Input (A : Schwinger r) : Prop where
  unit : ∀ i : Fin 0 → Index r, A i 0 = 1
  regular : Regular A
  covariant : Covariant A
  positive : MatrixPositive (pointForm A)
  symmetric : Permutation A

theorem Input.basic (h : Input A) : Basic (integrate h.regular) := by
  have et : E1a (integrate h.regular) :=
    translate h.regular (fun {_} v i {_} hx => Covariant.translation h.covariant v i hx)
  exact ⟨normalized h.regular h.unit,
    invariance h.regular et (fun {_ _} hu i {_} hx => h.covariant hu 0 i hx),
    (ordered h.regular).positive_iff.mpr h.positive,symmetry h.regular h.symmetric⟩

theorem Input.full (h : Input A) : FullDensity (integrate h.regular) A := by
  refine ⟨?_,h.regular,evaluate h.regular⟩
  intro n i
  have b := h.basic
  have d := E2.full_density b.positive b.normalized b.invariance b.symmetry
  have he : EqOn (densityOf (integrate h.regular) i) (A i) (clear n) :=
    TensorOS.recover (clear_open _) (fun _ hx => hx) (d.moderate i).continuous (h.regular i).continuous
      fun f _ _ => (d.pair i f).symm.trans (evaluate h.regular i f)
  intro x hx
  exact (d.analytic i _ hx).congr (he.eventuallyEq_of_mem ((clear_open _).mem_nhds hx))

theorem of_basic (h : Basic S) (d : FullDensity S A) : Input A := by
  refine ⟨density_zero d.ordered h.normalized,fun i => d.moderate i,?_,
    E2.point_positive h.positive d.ordered,?_⟩
  · intro n U hu v i x hx
    exact d.affine h.invariance hu v i hx
  intro n σ i x hx
  exact d.permuted h.symmetry σ i hx

theorem determine {T : Distributions r} (d : FullDensity S A) (e : FullDensity T A) :
    @S = @T := by
  funext n i
  apply ContinuousLinearMap.ext
  exact fun f => (d.pair i f).trans (e.pair i f).symm

theorem basic_iff : Input A ↔ ∃! X : Distributions r, FullDensity X A ∧ Basic X := by
  refine ⟨fun h => ⟨integrate h.regular,⟨h.full,h.basic⟩,fun _ k => determine k.1 h.full⟩,?_⟩
  rintro ⟨_,⟨d,h⟩,_⟩
  exact of_basic h d

/-- Pointwise OS II growth, with constants on finite submultiplets. -/
def Growth (A : Schwinger r) :=
  ∀ T : Set Tag, T.Finite → ∃ (D : ℝ) (a b : ℕ), 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      Estimate (A i) ((D * (n:ℝ)^a)^n) (n*b)

lemma Growth.congr {D : Schwinger r} (h : Growth A)
    (e : ∀ {n : ℕ} (i : Fin n → Index r), EqOn (A i) (D i) (clear n)) :
    Growth D := by
  intro T ht
  obtain ⟨C,a,b,hc,hb⟩ := h T ht
  refine ⟨C,a,b,hc,?_⟩
  intro n hn i hi x δ hx
  exact (congrArg norm (e i hx.clear).symm).le.trans (hb hn i hi x δ hx)

theorem growth_iff (h : Basic S) (d : FullDensity S A) : Growth A ↔ OriginalGrowth S := by
  have k := E2.full_density h.positive h.normalized h.invariance h.symmetry
  rw [← density_growth_iff h]
  exact ⟨fun a => Growth.congr (D := densityOf S) a (fun i => d.unique k i),
    fun a => Growth.congr (A := densityOf S) a (fun i => k.unique d i)⟩

end TensorOS.PointOS
