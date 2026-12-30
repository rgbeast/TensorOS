module

public import TensorOS.SiteGrowth

@[expose] public section

/-!
# Simultaneous holomorphic continuation of time gaps without smearing

The exponent is uniform in the real spatial arguments and in the
positive base separation. No pointwise Euclidean data are assumed.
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
open Gaps
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {A : Schwinger r} {a b : Word r}
variable {δ : ℝ} {p b₀ : ℕ} {T : Set Tag} {ι : Type} [Fintype ι]

def scheduled (A : Schwinger r) (i : Fin n → Index r) (x : Events n)
    (p : Marks ι n) (δ : ℝ) (t : ι → ℝ) :=
  A i (config x (p.stamp δ t))

def Uniform (A : Schwinger r) (i : Fin n → Index r) (p : Marks ι n) :=
  ∃ (C : ℝ) (b d : ℕ), 0 < C ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ x : Events n,
      Newton.JointBranch (scheduled A i x p δ) (Newton.joint (scheduled A i x p δ))
        (C * size ‖x‖ δ ^ b) d

lemma factorial_rewrite (hn : 0 < n) (hc : 0 < C) (hh : 0 < h) (b : ℕ) :
    (C * (n*h)^b)^n = Real.exp (n*(Real.log (C*h^b) + b*Real.log n)) := by
  rw [Real.exp_nat_mul,Real.exp_add,Real.exp_log (by positivity),Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < (n:ℝ)),mul_pow (n:ℝ),mul_comm ((n:ℝ)^b),mul_assoc]

lemma balance_rewrite (hc : 0 < C) (hh : 0 < h) (b n k : ℕ) :
    Balance.constant (Real.log (C*h^b)) b n k * 6^Balance.degree b n k =
    Balance.constant (Real.log C) b n k * 6^Balance.degree b n k * h^(b*n) := by
  have he : Real.log (C*h^b) = Real.log C + b*Real.log h := by
    rw [Real.log_mul hc.ne' (by positivity),Real.log_pow]
  rw [he,Balance.constant,Balance.constant,
    show n*(Real.log C + b*Real.log h + b*(Real.log n+1)) + 2*k =
      (n*(Real.log C + b*(Real.log n+1)) + 2*k) + (b*n:ℕ)*Real.log h by push_cast;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log hh,mul_right_comm]

theorem uniform (g : LinearGrowth S (components r T) s α β γ) (unit : Normalized S)
    (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p) (H : OrderedDensity S (recovered S))
    (hn : 0 < n) (i : Fin n → Index r) (hi : ∀ j, i j ∈ components r T) (q : Marks ι n) :
    Uniform (recovered S) i q := by
  obtain ⟨C,b,hc,hb⟩ := bound g unit et e hp
  let k := Fintype.card ι
  refine ⟨Balance.constant (Real.log C) b n k * 6^Balance.degree b n k,
    b*n,Balance.degree b n k,mul_pos (Balance.constant_pos _ _ _ _) (by positivity),
    fun δ hd hu x => ?_⟩
  let B := blocks H et.translation hd (components r T) ‖x‖
  let L := size ‖x‖ δ
  have hl : 0 < L := zero_lt_one.trans_le (size_one (norm_nonneg _) hd)
  have hB : B.FactorialBound (Real.log (C*L^b)) b := by
    intro m hm a t ht he
    rw [← factorial_rewrite hm hc hl]
    exact hb hm (norm_nonneg x) hd hu (Subtype.val ∘ a) (fun j => (a j).property) t ht he
  let a := fun j => (⟨(i j,x j),hi j,norm_le_pi_norm x j⟩ : allowed (components r T) ‖x‖)
  have h := B.joint (H.hankel et.translation e) hB hn q a
  rw [balance_rewrite hc hl] at h
  exact h

end Sites

variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}

theorem OSGrowth.joint_times (g : OSGrowth S) (unit : Normalized S) (et : E1 S) (e : E2 S)
    {ι : Type} [Fintype ι] (hn : 0 < n) (i : Fin n → Index r) (q : Marks ι n) :
    Sites.Uniform (recovered S) i q := by
  let T := Set.range fun j => (i j).1
  have ht : T.Finite := Set.finite_range _
  have hi : ∀ j, i j ∈ components r T := fun j => Set.mem_range_self j
  obtain ⟨p,hp⟩ := (ht.image r).bddAbove
  obtain ⟨s,α,β,γ,hg⟩ := g T ht
  exact Sites.uniform hg unit et e (p := p) (fun t h => hp (mem_image_of_mem r h))
    (e.ordered unit et) hn i hi q

end TensorOS
