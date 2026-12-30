module

public import TensorOS.SectorData

@[expose] public section

/-!
# Ordering the two blocks on opposite sides of the reflection plane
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

def blockPerm (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Fin.revPerm.trans σ) τ).trans finSumFinEquiv)

lemma block_perm {X : Type} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin n → X) (j : Fin m → X) :
    (Fin.append i j) ∘ blockPerm σ τ = joined (i ∘ σ) (j ∘ τ) := by
  funext k
  cases k using Fin.addCases <;> simp [blockPerm,joined,join_order]

lemma permuted_glue (i : Fin n → Index r) (j : Fin m → Index r)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (x : Events n) (y : Events m) :
    h.point (joined (i ∘ σ) (j ∘ τ)) (glue (x ∘ σ) (y ∘ τ)) =
      h.point (Fin.append i j) (Fin.append (theta x) y) := by
  have he := h.permute (blockPerm σ τ) (Fin.append i j) (Fin.append (theta x) y)
  change h.point _ ((Fin.append (theta x) y) ∘ blockPerm σ τ) = _ at he
  rw [block_perm,block_perm] at he
  exact he

def height (x : Events n) := ‖x‖+1

def rise (x : Events n) := x + fun _ => time (height x)

lemma rise_time (x : Events n) (k : Fin n) : 1 ≤ rise x k 0 := by
  have hh := (norm_le_pi_norm (x k) 0).trans (norm_le_pi_norm x k)
  rw [Real.norm_eq_abs] at hh
  simp only [rise,Pi.add_apply,time_time,height]
  linarith [(abs_le.mp hh).1]

def raised (i : Fin n → Index r) (hx : apartTimes x) : Word r :=
  let σ := hx.order.choose
  ⟨n,i ∘ σ,rise x ∘ σ,chronological_translate hx.order.choose_spec (time (height x)),
    fun k => lt_of_lt_of_le zero_lt_one (rise_time x (σ k))⟩

lemma raised_value (i : Fin n → Index r) (hx : apartTimes x) :
    h.point (raised i hx).labels (raised i hx).config = h.point i x := by
  have hu : Injective x := fun _ _ he => hx (congrFun he 0)
  exact (h.permute hx.order.choose i (rise x)).trans (by
    rw [rise,← move_one,h.translate _ i hu])

theorem raised_square (i : Fin n → Index r) (hx : apartTimes x) :
    ‖h.pstate (raised i hx)‖ ^ 2 =
      ‖h.point (Fin.append i i) (Fin.append (theta (rise x)) (rise x))‖ := by
  let e : E2 h.S := h.positive
  let a := raised i hx
  have he := congrArg norm (e.point_inner h.full.ordered a a)
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),pointForm,norm_mul,parity_norm,one_mul] at he
  exact he.trans (congrArg norm (permuted_glue h i i hx.order.choose hx.order.choose (rise x) (rise x)))

theorem raised_pair (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : apartTimes x) (hy : apartTimes y) {s : ℝ} (hs : 0 ≤ s) (d : Space3) :
    pointForm h.point (raised i hx) (((raised j hy).later s hs).across d) =
      parity i * h.point (Fin.append i j)
        (Fin.append (theta (rise x)) (rise y + (fun _ => time s) + fun _ => step d)) := by
  rw [pointForm]
  rw [← permuted_glue h i j hx.order.choose hy.order.choose,← parity_permute i hx.order.choose]
  rfl

end Reverse

end TensorOS
