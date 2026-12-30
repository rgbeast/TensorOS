module

public import TensorOS.GramRegularity
public import TensorOS.OrderedAnalyticity
public import TensorOS.SpatialStates
public import TensorOS.LocalWindow

@[expose] public section

/-!
# Real analyticity of the state with arbitrary positive-time insertions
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


namespace TensorOS.E2

open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ} (e : E2 S) (et : E1a S)

variable {n m : ℕ}

lemma glue_analytic (x : Events n) (y : Events m) :
    AnalyticAt ℝ (seam n m) (x,y) := by
  let g : Events n × Events m →L[ℝ] Events (n+m) :=
    { toFun := seam n m
      map_add' := by
        intro x y
        change glue (x.1+y.1) (x.2+y.2) = glue x.1 x.2 + glue y.1 y.2
        funext i
        cases i using Fin.addCases <;> simp [glue,JointVacuum.join_order]
      map_smul' := by
        intro c x
        change glue (c • x.1) (c • x.2) = c • glue x.1 x.2
        funext i
        cases i using Fin.addCases <;> simp [glue,JointVacuum.join_order]
      cont := (seam n m).continuous }
  exact g.analyticAt _

theorem point_analytic (h : OrderedDensity S A) (a : E1 S) (i : Fin n → Index r) :
    AnalyticOnNhd ℝ (e.point i) (positiveTimes n) := by
  intro x hx
  apply Gram.analytic_complex
  have hc := h.real_analytic a e (joined i i) _ (glue_ordered hx hx)
  refine ((analyticAt_const (v := parity i)).mul
    (hc.comp_of_eq (glue_analytic x x) rfl)).congr ?_
  filter_upwards [((positiveTimes_open _).prod (positiveTimes_open _)).mem_nhds
    (x := (x,x)) ⟨hx,hx⟩] with p hp
  exact (e.points h i i hp.1 hp.2).symm

lemma positive_convex (n : ℕ) : Convex ℝ (positiveTimes n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨Laplace.Window.convex _ hx.1 hy.1 ha hb hab,fun i => ?_⟩
  change 0 < a * x i 0 + b * y i 0
  rcases ha.eq_or_lt with he|hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx.2 i).le)
      (mul_pos (by linarith) (hy.2 i))
  exact add_pos_of_pos_of_nonneg (mul_pos hp (hx.2 i)) (mul_nonneg hb (hy.2 i).le)

end TensorOS.E2
