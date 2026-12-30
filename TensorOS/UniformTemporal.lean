module

public import TensorOS.NewtonExpense
public import TensorOS.Temporal
public import TensorOS.QualitativeTimes

@[expose] public section

/-!
# A uniform temporal estimate with order linear in the number of fields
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
open TensorOS.Gaps TensorOS.Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {T : Set Tag} {p s b : ℕ} {α β γ C δ : ℝ}

/-- Real ordered values at bounded times, with uniform control over the length.
The constants may depend on the finite set of field species. -/
def Sites.Rate (A : Schwinger r) (T : Set Tag) : Prop :=
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧
    ∀ {n : ℕ}, 0 < n → ∀ {R δ : ℝ}, 0 ≤ R → 0 < δ → δ ≤ 1 →
      ∀ (a : Fin n → Letter r), (∀ i, a i ∈ allowed (components r T) R) →
      ∀ t : Fin n → ℝ, Safe δ t → (∀ i, t i ≤ n*(2*δ+2)) →
      ‖value A a t‖ ≤ (C * (n*size R δ)^b)^n

def SiteGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → Sites.Rate (recovered S) T

theorem OSGrowth.sites (g : OSGrowth S) (unit : Normalized S) (et : E1 S) (e : E2 S) :
    SiteGrowth S := by
  intro T ht
  obtain ⟨p,hp⟩ := (ht.image r).bddAbove
  obtain ⟨s,α,β,γ,hg⟩ := g T ht
  exact Sites.bound hg unit et e (p := p) (fun t h => hp (mem_image_of_mem r h))

/-- An explicit simultaneous coefficient estimate before summation. -/
theorem Sites.Rate.grid_bound (g : Sites.Rate (recovered S) T)
    (et : E1 S) (e : E2 S) (H : OrderedDensity S (recovered S)) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧
      ∀ {n : ℕ}, 0 < n → ∀ (i : Fin n → Index r), (∀ j, i j ∈ components r T) →
      ∀ {ι : Type} [Fintype ι] (q : Marks ι n) (x : Events n) (δ : ℝ), 0 < δ → δ ≤ 1 →
      Newton.TotalGrowth (Newton.gridValues (scheduled (recovered S) i x q δ))
        (Balance.Sharp.constant (Real.log (C * size ‖x‖ δ ^ b)) b n (Fintype.card ι))
        (Balance.Sharp.degree b n) := by
  obtain ⟨C,b,hc,hb⟩ := g
  refine ⟨C,b,hc,?_⟩
  intro n hn i hi ι _ q x δ hd hu
  let B := blocks H et.translation hd (components r T) ‖x‖
  let L := size ‖x‖ δ
  have hl : 0 < L := zero_lt_one.trans_le (size_one (norm_nonneg _) hd)
  have hB : B.FactorialBound (Real.log (C*L^b)) b := by
    intro m hm a t ht he
    rw [← factorial_rewrite hm hc hl]
    exact hb hm (norm_nonneg x) hd hu (Subtype.val ∘ a) (fun j => (a j).property) t ht he
  let a := fun j => (⟨(i j,x j),hi j,norm_le_pi_norm x j⟩ : allowed (components r T) ‖x‖)
  exact B.closed.total_growth (H.hankel et.translation e) (B.real_bound hB) (B.member hn q a)

namespace Chronos

lemma common_factor {z : Fin (n+1) → ℂ} (hd : 0 < δ) (hu : δ ≤ 1) (hz : Margin δ z)
    (x : Events (n+1)) (j : Fin n) :
    2 + (1+‖gaps (δ/4) z j‖)^2/(gaps (δ/4) z j).re ≤ 10*(weight δ x z)^3 := by
  have h := single_bound hd hu hz x 0 j
  simp only [Newton.factor,multiplier,Nat.factorial_zero,Nat.cast_one,mul_one,
    zero_add,mul_one,pow_one] at h
  linarith

/-- A single arity-linear exponent works for the whole time domain
and all component words over the given finite set of species. -/
def UniformRate (r : Tag → ℕ) (T : Set Tag) (G : Family r) : Prop :=
  ∃ (D : ℝ) (q : ℕ), 1 ≤ D ∧ 0 < q ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ (x : Events n) (z : Fin n → ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → Margin δ z →
        ‖G i x z‖ ≤ D^(n^2) * weight δ x z ^ (q*n)

end Chronos

open Chronos

theorem SiteGrowth.uniform_temporal (g : SiteGrowth S) (unit : Normalized S)
    (et : E1 S) (e : E2 S) (T : Set Tag) (ht : T.Finite) :
    UniformRate r T (Chronos.extension (recovered S)) := by
  have H := e.ordered unit et
  obtain ⟨C,b,hc,hb⟩ := (g T ht).grid_bound et e H
  refine ⟨(Rates.base C b)^(64*b+16),64*b+16,one_le_pow₀ (Rates.base_one hc b),by omega,?_⟩
  intro n hn i hi x z δ hd hu hz
  cases n with
  | zero => omega
  | succ n =>
    have ha := admitted_quarter hd hu hz
    have hh := hb hn i hi (Gaps.all n) x (δ/4) ha.1 ha.2.1
    rw [Fintype.card_fin] at hh
    have hw : 1 ≤ weight δ x z := weight_one hd
    have hl : 0 < size ‖x‖ (δ/4) := zero_lt_one.trans_le (size_one (norm_nonneg _) ha.1)
    have h₂ : 2 ≤ 10*(weight δ x z)^3 := by linarith [one_le_pow₀ hw (n := 3)]
    have ht := hh.bound ha.2.2 h₂ (common_factor hd hu hz x)
    rw [Fintype.card_fin] at ht
    change ‖combined (recovered S) i x z‖ ≤ _
    rw [combined_eq H et.translation
      (Sites.branches H et.translation e hn i (Gaps.all n)) x ha,← Rates.budget_power]
    exact ht.trans ((Rates.budget hc hw (weight_radius hd) hn b).expense_le hc hl
      (zero_le_one.trans hw) (Nat.le_succ n) hn)

theorem OSGrowth.uniform_temporal (g : OSGrowth S) (unit : Normalized S)
    (et : E1 S) (e : E2 S) (T : Set Tag) (ht : T.Finite) :
    UniformRate r T (Chronos.extension (recovered S)) :=
  (g.sites unit et e).uniform_temporal unit et e T ht

end TensorOS
