module

public import TensorOS.DiscreteConvex
public import TensorOS.DiagonalGap

@[expose] public section

/-!
# Centered packet vectors at half-integer times and their log-convex Gram matrices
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

def TailBound (S : Distributions r) (s μ : ℝ) (a : Packet r) :=
  Hankel.Polynomial (fun k => (connected S (k*s) a a).re / Real.exp (-(s*μ))^k)

theorem DiagonalBound.tail (h : DiagonalBound S s μ) (et : E1a S) (hs : 0 < s)
    (a : Packet r) : TailBound S s μ a := by
  refine ⟨(connected S 0 a a).re,0,fun k _ => ?_⟩
  rw [pow_zero,mul_one]
  exact (div_le_iff₀' (by positivity)).mpr (h.iterate et hs a k)

namespace E2
variable (e : E2 S) (u : Normalized S) (et : E1a S) (hs : 0 < s)

def row (a : Packet r) (k : ℕ) :=
  e.fluctuation (a.later (k*s/2) (by positivity))

include u et

lemma row_gram (a b : Packet r) (j k : ℕ) :
    ⟪e.row hs a j,e.row hs b k⟫_ℂ = connected S (j*s/2+k*s/2) a b :=
  e.fluctuation_shift et u _ _ _ _

lemma row_balance (a b : Packet r) (k : ℕ) :
    ⟪e.row hs a (k+1),e.row hs b (k+1)⟫_ℂ = ⟪e.row hs a k,e.row hs b (k+2)⟫_ℂ := by
  rw [e.row_gram u et,e.row_gram u et]
  push_cast
  ring_nf

lemma row_square (a b : Packet r) (k : ℕ) :
    ⟪e.row hs a k,e.row hs b k⟫_ℂ = connected S (k*s) a b := by
  rw [e.row_gram u et,add_halves]

lemma row_norm (a : Packet r) (k : ℕ) :
    ‖e.row hs a k‖^2 = (connected S (k*s) a a).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),e.row_square u et]
  rfl

end E2

theorem TailBound.step {a : Packet r} (g : TailBound S s μ a)
    (u : Normalized S) (et : E1a S) (e : E2 S) (hs : 0 < s) :
    (connected S s a a).re ≤ Real.exp (-(s*μ)) * (connected S 0 a a).re := by
  have hh : Hankel.Polynomial (fun k => ‖e.row hs a k‖^2 / Real.exp (-(s*μ))^k) := by
    simp only [e.row_norm u et]
    exact g
  have h := Hankel.one_step (Real.exp_pos _) (e.row_balance u et hs a a) hh
  simpa only [e.row_norm u et,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] using! h

end TensorOS
