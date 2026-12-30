module

public import TensorOS.MasslessShell
public import TensorOS.PointSpectrum

@[expose] public section

/-!
# No positive energy gap for any nonempty product
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.Gaussian

open scoped InnerProductSpace
open MeasureTheory
open Scalar (rank label)
open Separated
variable {n m : ℕ}

open ComponentData (Kernels WightmanAxioms)
open JointVacuum (join_order)

lemma two_sites (x : Events 2) : moment (array x) = covariance (x 0) (x 1) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    ⟨fun p => ![p.1,p.2],fun m => (m 0,m 1),by intro p; rfl,
      by intro m; funext i; fin_cases i <;> rfl⟩
  rw [moment_even _ (k := 1) (by simp),difference,← e.sum_comp,Fintype.sum_prod_type]
  have hz (p : Bool × Bool) : e p 0 = p.1 := rfl
  have ho (p : Bool × Bool) : e p 1 = p.2 := rfl
  simp [sign,quadratic,polarity,edgeWeight,bit,Fin.sum_univ_two,
    Fin.prod_univ_two,hz,ho,array,covariance_symm (x 1) (x 0)]
  ring

def single {t : ℝ} (ht : 0 < t) : Word rank :=
  ⟨1,fun _ => label,fun _ => time t,⟨fun i j hij => (by omega),fun _ => by simpa⟩⟩

lemma one_value {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 0 < p) :
    density p (single ht).labels (single ht).config = 0 := by
  have he (x : Events 1) : moment (array x) = 0 := by
    have hs : ¬ 2*(Fintype.card (Fin 1)/2) = Fintype.card (Fin 1) := by decide
    simp only [moment,hs,↓reduceIte]
  change (↑(moment (array (fun _ : Fin 1 => time t))^p) : ℂ) = _
  rw [he,zero_pow hp.ne',Complex.ofReal_zero]

theorem two_value {t : ℝ} (ht : 0 < t) (p : ℕ) (s : ℝ) :
    pointGap (density p) (single ht) (single ht) s =
      Complex.ofReal (((2*t+s)^2)⁻¹ ^ p) := by
  let x : Events 2 := glue (n := 1) (m := 1) (fun _ => time t)
      (fun _ => time t + time s)
  have hx : x 1 - x 0 = time (2*t+s) := by
    change (time t + time s) - reflect (time t) = _
    rw [reflect_time,sub_neg_eq_add,two_mul,time_add,time_add]
    abel
  have hr (u : ℝ) : radiusSq (time u) = u^2 := by
    simp [radiusSq,time]
  rw [pointGap,show parity (single ht).labels = 1 by simp [parity,rank],one_mul]
  change (↑(moment (array x)^p) : ℂ) = _
  rw [two_sites,covariance,hx,hr]

lemma single_centered {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 0 < p) (s : ℝ) :
    (PointOS.centered (density p) s (single ht) (single ht)).re = ((2*t+s)^2)⁻¹ ^ p := by
  rw [PointOS.centered,one_value ht hp,two_value,mul_zero,sub_zero,Complex.ofReal_re]

theorem no_step {p : ℕ} (hp : 0 < p) {μ : ℝ} (hm : 0 < μ) :
    ¬ PointOS.Gap (density p) 1 μ := by
  intro h
  have hl : Tendsto (fun k : ℕ => (1-1/((k:ℝ)+1))^(2*p)) atTop (𝓝 1) := by
    simpa using! ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).pow (2*p)
  apply (Real.exp_lt_one_iff.mpr (show -(1*μ) < 0 by linarith)).not_ge
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have ht : 0 < (k:ℝ)/2 := by positivity
  have hh := h (single ht)
  rw [single_centered ht hp,single_centered ht hp,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    add_zero] at hh
  refine le_trans ?_ ((div_le_iff₀ (by positivity)).mpr hh)
  rw [pow_mul,← div_pow]
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem gapless {p : ℕ} (hp : 0 < p) {B : Kernels rank}
    (d : FullBoundary (hierarchy p) B) (w : WightmanAxioms B)
    {μ : ℝ} (hm : 0 < μ) : ¬ EnergyGap w μ :=
  fun g => no_step hp hm ((PointOS.energy_iff (full p).ordered d w one_pos μ).mp g)

end TensorOS.Gaussian
