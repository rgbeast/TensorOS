module

public import TensorOS.ClockMotions

@[expose] public section

/-!
# The vacuum coefficient and the diagonal norm in the complex-time representation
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
namespace PositiveClock
open Complex (I)
open Metric
open Newton (disk asComplex)
open Sites
variable {n m : ℕ} {z : Fin n → ℂ} {w : Fin m → ℂ}
open JointVacuum (join_order)
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {A : Schwinger r}
    {i : Fin n → Index r} {j : Fin m → Index r} {x : Events n} {y : Events m}

def vacuum (e : E2 S) : e.Space :=
  ket (Fin.elim0 : Fin 0 → Index r) 0 e 0

lemma zero_window : (0 : Fin 0 → ℂ) ∈ window 0 :=
  ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩

lemma empty_join {X : Type} (f : Fin 0 → X) (g : Fin n → X) (k : Fin (0+n)) :
    joined f g k = g (Fin.cast (Nat.zero_add n) k) := by
  cases k using Fin.addCases with
  | left j => exact Fin.elim0 j
  | right j =>
    rw [joined,join_order,Fin.append_right]
    congr 1
    exact Fin.ext (by simp)

variable (h : OrderedDensity S A) (et : E1a S) (e : E2 S)
    (i : Fin n → Index r) (x : Events n)
include h et

theorem amplitude (hz : z ∈ window n) :
    ⟪vacuum e,ket i x e z⟫_ℂ = Chronos.extension A i x z := by
  unfold vacuum
  rw [ket_inner _ _ _ _ h et e zero_window hz,kernel,
    show parity (Fin.elim0 : Fin 0 → Index r) = 1 by simp [parity],one_mul]
  exact Chronos.length_cast _ _ _ _ _ _ _ (Nat.zero_add n)
    (empty_join _ _) (empty_join _ _) (empty_join _ _)

theorem vacuum_norm (u : Normalized S) : ‖vacuum e‖ = 1 := by
  have he : ⟪vacuum e,vacuum e⟫_ℂ = 1 :=
    (amplitude h et e _ _ zero_window).trans (density_zero h u _)
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_one,Complex.ofReal_inj] at he
  nlinarith [norm_nonneg (vacuum e)]

lemma dominated (u : Normalized S) (hz : z ∈ window n) :
    ‖Chronos.extension A i x z‖ ≤ ‖ket i x e z‖ := by
  rw [← amplitude h et e i x hz]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [vacuum_norm h et e u,one_mul])

theorem norm_sq (hz : z ∈ window n) :
    ‖ket i x e z‖ ^ 2 =
      ‖Chronos.extension A (joined i i) (joined x x) (pair (conj ∘ z) z)‖ := by
  have he := congrArg norm (ket_inner i i x x h et e hz hz)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    kernel,norm_mul,parity_norm,one_mul] at he
  exact he

end PositiveClock

end TensorOS
