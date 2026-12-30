module

public import TensorOS.ConstantHierarchy

@[expose] public section

/-!
# The factorial hypothesis for constant densities

For this family the full coordinate estimate is equivalent to an
elementary bound on the even moments. The nodes at times 1,3,5,...
keep the cost polynomial in the order.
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

namespace TensorOS.Moment
open MeasureTheory
open Scalar (rank label)
open RealDiagonal
variable {m r : ℕ → ℝ} {n : ℕ}

def columns (n : ℕ) : Target n :=
  ⟨(fun i => time (2*i.val + 1), 1), one_pos, le_rfl, by
    simp only [time_time]
    constructor
    · intro i
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    intro i j hij
    have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    linarith⟩

lemma columns_bound (hn : 0 < n) : budget (columns n) ≤ 4*(n:ℝ)^2 := by
  have he : ‖x (columns n)‖ ≤ 2*n := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (time_norm (2*i.val+1)).trans
    rw [abs_of_nonneg (by positivity)]
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold budget Sites.size
  rw [show spacing (columns n) = 1 from rfl, inv_one]
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

def PowerBound (m : ℕ → ℝ) :=
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ n : ℕ, 0 < n → |m (n+n)| ≤ (C * (n : ℝ)^b)^(n+n)

theorem power_iff (h : Basic (hierarchy m)) : OriginalGrowth (hierarchy m) ↔ PowerBound m := by
  constructor
  · intro g
    obtain ⟨C,b,hc,hg⟩ := (local_packet_growth_iff h).mpr g univ (finite_univ)
    refine ⟨C*4^b,2*b,by positivity,?_⟩
    intro n hn
    let i : Fin n → Index rank := fun _ => label
    let P := ProbeFamily.standard
    let t := columns n
    have hb := hg hn i (fun _ => mem_univ _) t (P.localTest t 0) (P.near t 0)
    have hm : (∫ y, ‖(P.localTest t 0).f y‖) = 1 := (P.normalized t 0).mass
    rw [hm,one_pow,mul_one] at hb
    rw [← reading P i t 0, mul_assoc, pow_mul, ← mul_pow]
    exact hb.trans (pow_le_pow_left₀
      (mul_nonneg hc.le (pow_nonneg (budget_pos _ hn).le _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (budget_pos _ hn).le
        (columns_bound hn) _) hc.le) _)
  · rintro ⟨C,b,hc,hb⟩
    apply (uniform_readings_iff h ProbeFamily.standard).mp
    intro T _
    obtain ⟨c,hc'⟩ := exists_nat_gt C
    refine ⟨c,b,?_⟩
    intro n hn i _ t _ k
    change readings ProbeFamily.standard (hierarchy m) i t k ≤ _
    rw [reading]
    have ht : (n : ℝ) ≤ budget t := le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Sites.size_one (norm_nonneg _) t.property.1)
    exact (hb n hn).trans <| pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hc'.trans (lt_add_one _)).le (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _)
        (by positivity) (by positivity)) _

theorem no_power {z : ℝ} (hz : 0 < z) (hf : ∀ n, fast n ≤ z * m n) : ¬ PowerBound m := by
  rintro ⟨C,b,hc,hb⟩
  have he : Tendsto (fun n : ℕ => Real.exp (n : ℝ) / (n : ℝ)^b) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop b).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (he.eventually (eventually_gt_atTop ((1+z)*C)))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi : (1+z) * (C*(n:ℝ)^b) < Real.exp n := by
    rw [← mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp h
  have ha := pow_lt_pow_left₀ hi (by positivity) (show n+n ≠ 0 by omega)
  rw [mul_pow, ← Real.exp_nat_mul] at ha
  have hx : Real.exp ((n+n:ℕ) * (n:ℝ)) ≤ fast (n+n) := by
    rw [fast, Real.exp_le_exp]
    push_cast
    nlinarith
  have hz' : z ≤ (1+z)^(n+n) :=
    le_trans (by linarith : z ≤ 1+z) (le_self_pow₀ (by linarith) (by omega))
  exact ((ha.trans_le (hx.trans (hf _))).not_ge
    (mul_le_mul hz' ((le_abs_self _).trans (hb n hn)) (by
      exact nonneg_of_mul_nonneg_right ((Real.exp_pos _).le.trans (hf _)) hz)
      (by positivity)))

end TensorOS.Moment
