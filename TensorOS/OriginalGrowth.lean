module

public import TensorOS.CoordinateCost

@[expose] public section

/-!
# Coordinate versions of E0′ and R0′

The constants are uniform on each finite alphabet of field species.
The vacuum normalization in E0′ is stated separately as Normalized,
already included in Euclidean.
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
open ComponentData (Kernels WightmanAxioms)
open Coordinates
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {B : Kernels r}

/-- OS II (4.1) at positive arities with the original coordinate seminorm. -/
def OriginalGrowth (S : Distributions r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (s : ℕ) (α γ : ℝ), 0 < s ∧ 0 < α ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ f : ZeroTest n, ‖S i f‖ ≤ α * (n.factorial:ℝ)^γ * Coordinates.original n (n*s) f.val

/-- OS II (4.3) for every mixed tensor component in time-first coordinates. -/
def OutputGrowth (B : Kernels r) : Prop :=
  ∀ T : Set Tag, T.Finite → ∃ (w : ℕ) (A D : ℝ), 0 < w ∧ 0 < A ∧ 0 < D ∧
    ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index r, (∀ j, i j ∈ components r T) →
      ∀ f : Test n, ‖B i (transport n f)‖ ≤ A * D^(n^2) * Coordinates.original n (n*w) f

theorem OriginalGrowth.linear (h : OriginalGrowth S) : OSGrowth S := by
  intro T ht
  obtain ⟨s,α,γ,_,ha,hh⟩ := h T ht
  exact ⟨s,α,base s,γ+s,ha,base_pos s,
    fun hn i hi f => (hh hn i hi f).trans (input ha hn f.val s)⟩

theorem OSGrowth.original (h : OSGrowth S) : OriginalGrowth S := by
  intro T ht
  obtain ⟨s,α,β,γ,hg⟩ := h T ht
  have ha := hg.alpha
  have hb := hg.beta
  obtain ⟨q,hq⟩ := geometric_factorial (mul_pos hb (base_pos (s+1)))
  refine ⟨s+1,α*2^q,γ+((s+1:ℕ):ℝ)+q,Nat.succ_pos _,by positivity,?_⟩
  intro n hn i hi f
  have hh := original_nonneg f.val (s+1)
  have hz := (order_succ f.val s).trans ((le_original f.val (s+1)).trans
    (mul_le_mul_of_nonneg_right (loss_factorial hn _) hh))
  apply ((hg.bound hn i hi f).trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans
  calc
    _ = (β*base (s+1))^n * (α * (n.factorial:ℝ)^γ * (n.factorial:ℝ)^(s+1) *
        Coordinates.original n (n*(s+1)) f.val) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (hq n) (by positivity :
        0 ≤ α * (n.factorial:ℝ)^γ * (n.factorial:ℝ)^(s+1) *
          Coordinates.original n (n*(s+1)) f.val)).trans_eq
      rw [Real.rpow_add (by positivity),Real.rpow_add (by positivity),
        Real.rpow_natCast,Real.rpow_natCast]
      ring

theorem WightmanGrowth.original (h : WightmanGrowth B) : OutputGrowth B := by
  intro T ht
  obtain ⟨D,w,hd,hw,hb⟩ := h T ht
  refine ⟨w,1,D*10^w,hw,one_pos,by positivity,?_⟩
  intro n hn i hi f
  have hh := original_nonneg f w
  have hz := (le_original f w).trans (mul_le_mul_of_nonneg_right (loss_quadratic hn w) hh)
  apply ((hb hn i hi f).trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans_eq
  rw [one_mul,mul_pow,mul_assoc]

theorem OutputGrowth.square (h : OutputGrowth B) : WightmanGrowth B := by
  intro T ht
  obtain ⟨w,A,D,hw,ha,hd,hb⟩ := h T ht
  refine ⟨max 1 A * max 1 D * 10^w,w,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
    (one_le_pow₀ (by norm_num)),hw,?_⟩
  intro n hn i hi f
  have hz := (original_le f w).trans (mul_le_mul_of_nonneg_right (loss_quadratic hn w)
    (by positivity : 0 ≤ aritySeminorm n w f))
  apply ((hb hn i hi f).trans (mul_le_mul_of_nonneg_left hz (by positivity))).trans
  have hh : A ≤ max 1 A ^ (n^2) := (le_max_right ..).trans
    (le_self_pow₀ (le_max_left ..) (by positivity))
  rw [mul_pow (_ * _),mul_pow (max _ A),mul_assoc (_*_)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_left₀ hd.le (le_max_right ..) _) (by positivity)
      (by positivity)) (by positivity)

theorem originalGrowth_iff : OriginalGrowth S ↔ OSGrowth S :=
  ⟨OriginalGrowth.linear,OSGrowth.original⟩

theorem outputGrowth_iff : OutputGrowth B ↔ WightmanGrowth B :=
  ⟨OutputGrowth.square,WightmanGrowth.original⟩

/-- The E′ to R′ implication in the OS II coordinate convention. -/
theorem tensor_os_original (e : Euclidean S) (g : OriginalGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B := by
  obtain ⟨B,⟨h,hw,hg⟩,_⟩ := tensor_os_ii e g.linear
  exact ⟨B,⟨h,hw,hg.original⟩,fun _ k => k.1.unique h⟩

end TensorOS
