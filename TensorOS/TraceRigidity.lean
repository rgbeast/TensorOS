module

public import TensorOS.ReverseCluster

@[expose] public section

/-!
# Identity on one ordered chamber determines every analytic Wick value

First move times while a spatial coordinate separates the points. Then
move that coordinate while the times separate them. Continuity removes
the last equal-time restriction. No symmetry assumption is used.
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
open Separated
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S T : Distributions r} {B : ComponentData.Kernels r}
variable {F H : AnalyticData.Family r}
namespace Separated
variable {f g : Events n → ℂ}

lemma adjust (hf : AnalyticOnNhd ℝ f (clear n)) (hg : AnalyticOnNhd ℝ g (clear n))
    {x : Events n} {j k : Fin 4} (hjk : j ≠ k) (hx : Injective (fun i => x i j))
    (he : ∀ y : Events n, StrictMono (fun i => y i k) → f y = g y) : f x = g x := by
  let y : Events n := fun i => Function.update (x i) k (i.val : ℝ)
  let p := fun t : ℝ => x + t • (y-x)
  have hp : AnalyticOnNhd ℝ p univ := fun t _ =>
    (analyticAt_const (v := x)).add (analyticAt_id.smul (analyticAt_const (v := y-x)))
  have hs : MapsTo p univ (clear n) := by
    intro t _ a b h
    apply hx
    simpa [p,y,hjk] using congrFun h j
  have hc : Continuous p := continuousOn_univ.mp hp.continuousOn
  have hcoord (i : Fin n) : Continuous (fun t => p t i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp hc)
  have hu : f ∘ p =ᶠ[𝓝 1] g ∘ p := by
    have hr : ∀ᶠ t in 𝓝 (1:ℝ), StrictMono (fun i => p t i k) := by
      unfold StrictMono
      simp only [eventually_all]
      intro a b hab
      have hm : p 1 a k < p 1 b k := by simpa [p,y] using hab
      exact (isOpen_lt (hcoord a) (hcoord b)).mem_nhds hm
    exact hr.mono fun t h => he _ h
  have hz := (hf.comp hp hs).eqOn_of_preconnected_of_eventuallyEq
    (hg.comp hp hs) isPreconnected_univ (mem_univ _) hu (mem_univ (0:ℝ))
  simpa [p] using hz

theorem analytic_ordered (hf : AnalyticOnNhd ℝ f (clear n)) (hg : AnalyticOnNhd ℝ g (clear n))
    (he : EqOn f g (chronological n)) : EqOn f g (clear n) := by
  apply eq_of_times hf.continuousOn hg.continuousOn
  intro x hx
  apply adjust hf hg (j := 0) (k := 1) (by decide) hx
  intro y hy
  exact adjust hf hg (j := 1) (k := 0) (by decide) hy.injective (fun _ h => he h)

end Separated

theorem FullBoundary.trace (p : WickPair S F) (q : WickPair T H)
    (u : AnalyticData.Represents F B) (v : AnalyticData.Represents H B)
    (i : Fin n → Index r) : EqOn (euclideanTrace F i) (euclideanTrace H i) (clear n) := by
  apply analytic_ordered (p.real_analytic _) (q.real_analytic _)
  intro x hx
  have hd := wick_mem.mpr hx
  exact congrArg (factors i * ·) (((u i).agrees hd).trans ((v i).agrees hd).symm)

theorem FullBoundary.left_unique (a : FullBoundary S B) (b : FullBoundary T B) : @S = @T := by
  obtain ⟨F,p,u⟩ := a
  obtain ⟨H,q,v⟩ := b
  funext n i
  apply ContinuousLinearMap.ext
  intro f
  rw [p.pair,q.pair,Reverse.flat_congr (FullBoundary.trace p q u v i) f]

end TensorOS
