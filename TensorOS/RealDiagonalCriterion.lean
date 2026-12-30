module

public import TensorOS.RealDiagonal

@[expose] public section

/-!
# The quantitative theorem from a real, arity-uniform dictionary

In contrast with the per-word range test, the constants here are common
to all words from a finite set of species. No oscillatory combinations are
needed in this sufficient condition.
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
open Gaps Sites
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {T : Set Tag} {R δ : ℝ} {S : Distributions r} {A : Schwinger r}

open RealDiagonal (grid budget diagonal)
open ComponentData (Kernels WightmanAxioms)

def DiagonalGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (C b : ℕ), ∀ {n : ℕ}, 0 < n →
    ∀ (i : Fin n → Index r), (∀ j, i j ∈ components r T) →
    ∀ t ∈ grid n, ∀ᶠ k in atTop,
      ‖S (joined i i) (RealDiagonal.test t k)‖ ≤ (((C:ℝ)+1)*budget t ^ b)^(n+n)

theorem diagonal_growth_iff (u : Normalized S) (e : E1 S) (p : E2 S) :
    DiagonalGrowth S ↔ ReflectedGrowth S := by
  have h := p.ordered u e
  constructor
  · intro g T ht
    obtain ⟨C,b,hb⟩ := g T ht
    refine ⟨C+1,b,by positivity,?_⟩
    intro n hn δ hd hu i hi x hs
    let t : RealDiagonal.Target n := ⟨(x,δ),hd,hu,hs⟩
    have hc := isClosed_le (RealDiagonal.continuous_diagonal h i)
      (g := fun s => (((C:ℝ)+1)*budget s ^ b)^(n+n))
      ((continuous_const.mul ((RealDiagonal.continuous_budget n).pow b)).pow _)
    have hh : ∀ s ∈ grid n, diagonal (recovered S) i s ≤ (((C:ℝ)+1)*budget s ^ b)^(n+n) :=
      fun s h' => le_of_tendsto (RealDiagonal.limit h i s) (hb hn i hi s h')
    exact closure_minimal (fun t ht => hh t ht) hc (RealDiagonal.dense n t)
  · intro g T ht
    obtain ⟨D,b,hD,hb⟩ := g T ht
    obtain ⟨C,hC⟩ := exists_nat_gt D
    refine ⟨C,b,?_⟩
    intro n hn i hi t _
    have ht : diagonal (recovered S) i t < (((C:ℝ)+1)*budget t ^ b)^(n+n) := by
      have hm := RealDiagonal.budget_pos t hn
      apply (hb hn t.property.1 t.property.2.1 i hi t.val.1 t.property.2.2).trans_lt
      exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (hC.trans (lt_add_one _)) (pow_pos hm _))
        (mul_nonneg hD.le (pow_nonneg hm.le _)) (by omega)
    exact (RealDiagonal.limit h i t).eventually (ge_mem_nhds ht)

theorem OSGrowth.diagonal (g : OSGrowth S) (u : Normalized S) (e : E1 S) (p : E2 S) :
    DiagonalGrowth S :=
  (diagonal_growth_iff u e p).mpr (g.reflected u e p)

theorem tensor_os_diagonal (e : Euclidean S) (g : DiagonalGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_reflected e ((diagonal_growth_iff e.normalized e.invariance e.positive).mp g)

end TensorOS
