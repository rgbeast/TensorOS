module

public import TensorOS.DiscretePackets

@[expose] public section

/-!
# Recovering the full gap matrix from individual packet inequalities

A bound on each word separately propagates to long times before any
finite superposition is taken. This removes losses from the triangle
inequality even if the resulting linear combination is null.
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
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}

theorem DiagonalBound.matrix (h : DiagonalBound S s μ) (u : Normalized S)
    (et : E1a S) (e : E2 S) (hs : 0 < s) : PacketBound S s μ := by
  intro ι I a c
  let d := Real.exp (-(s*μ))
  let x (i : ι) := e.row hs (a i)
  let y (n : ℕ) := ∑ i ∈ I, c i • x i n
  have hg (i : ι) (n : ℕ) : ‖x i n‖^2 ≤ d^n * ‖x i 0‖^2 := by
    simp only [x,e.row_norm u et,Nat.cast_zero,zero_mul]
    exact h.iterate et hs _ _
  have hh : ‖y 1‖^2 ≤ d * ‖y 0‖^2 :=
    Hankel.combination x (Real.exp_pos _) (fun _ _ => e.row_balance u et hs _ _) hg I c
  refine ⟨d * ‖y 0‖^2 - ‖y 1‖^2,sub_nonneg.mpr hh,?_⟩
  have he (k : ℕ) : (↑(‖y k‖^2) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, conj (c i) * c j * connected S (k*s) (a i) (a j) := by
    unfold y
    rw [Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K,sum_inner]
    simp only [x,inner_sum,inner_smul_right,inner_smul_left,
      e.row_square u et,mul_assoc,mul_left_comm]
  rw [Complex.ofReal_sub,Complex.ofReal_mul,he,he]
  simp only [Nat.cast_zero,zero_mul,Nat.cast_one,one_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [stepMatrix,d]
  ring

theorem diagonal_iff (u : Normalized S) (et : E1a S) (e : E2 S) (hs : 0 < s) (μ : ℝ) :
    DiagonalBound S s μ ↔ PacketBound S s μ :=
  ⟨fun h => h.matrix u et e hs,fun h => PacketBound.diagonal h⟩

theorem tail_iff (u : Normalized S) (et : E1a S) (e : E2 S) (hs : 0 < s) (μ : ℝ) :
    (∀ a, TailBound S s μ a) ↔ DiagonalBound S s μ :=
  ⟨fun h a => (h a).step u et e hs,fun h => h.tail et hs⟩

end TensorOS
