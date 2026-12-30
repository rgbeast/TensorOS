module

public import TensorOS.MasslessFields
public import TensorOS.ExactShell

@[expose] public section

/-!
# Sharp factorial order and sharp singularity of compact shell estimates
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

open Shell
variable {S : Distributions rank} {p q b e : ℕ}

/-- Raising both sides to b avoids fractional powers. The factorial
order is q/b and the separation order per site is e/b. -/
def ShellOrder (S : Distributions rank) (b q e : ℕ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ i : Fin n → Index rank,
    ∀ {δ : ℝ}, 0 < δ → ∀ f : ZeroTest n, HasCompactSupport ⇑f.val →
    (∀ y, f.val y ≠ 0 → EuclideanSep y δ) →
      ‖S i f‖^b ≤ C^n * (n.factorial:ℝ)^q * (1 + (δ⁻¹)^(n*e)) *
        (∫ x, ‖f.val x‖)^b

lemma channel_order : ChannelShell S ↔ ∃ e, ShellOrder S 1 2 e := by
  constructor
  · rintro ⟨C,u,hc,h⟩
    refine ⟨u label,C label,hc _,?_⟩
    intro n hn i δ hδ f hf hs
    have hi : i = fun _ => label := funext fun _ => Scalar.unique_label _
    subst i
    simpa using h hn (fun _ => label) hδ f hf hs
  rintro ⟨e,C,hc,h⟩
  refine ⟨fun _ => C,fun _ => e,fun _ => hc,?_⟩
  intro n hn i δ hδ f hf hs
  simpa using h hn i hδ f hf hs

lemma order_iff (hb : b ≠ 0) :
    ShellOrder (hierarchy p) b q e ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {δ : ℝ}, 0 < δ → ∀ y : Events n, EuclideanSep y δ →
      |value (p*b) y| ≤ C^n * (n.factorial:ℝ)^q * (1 + (δ⁻¹)^(n*e)) := by
  have key (C : ℝ) (hc : 1 ≤ C) {n : ℕ} (i : Fin n → Index rank) :=
    sharp_iff (L := fun δ => C^n * (n.factorial:ℝ)^q * (1 + (δ⁻¹)^(n*e))) (i := i)
      (full p) hb (fun t ht => by have := ht.ne'; fun_prop)
      (fun t ht => by have := zero_lt_one.trans_le hc; positivity)
  have hv {n : ℕ} (i : Fin n → Index rank) (y : Events n) :
      ‖density p i y‖^b = |value (p*b) y| := by
    rw [density,Complex.norm_real,Real.norm_eq_abs,value,value,pow_mul,abs_pow (moment _ ^ p)]
  simp only [hv] at key
  constructor <;> rintro ⟨C,hc,h⟩
  · refine ⟨C,hc,?_⟩
    intro n hn
    exact (key C hc (fun _ : Fin n => label)).mp (h hn _)
  refine ⟨C,hc,?_⟩
  intro n hn i
  exact (key C hc i).mpr (h hn)

theorem sharp (p b q e : ℕ) (hb : b ≠ 0) :
    ShellOrder (hierarchy p) b q e ↔ p*b ≤ 4*q ∧ p*b ≤ e := by
  rw [order_iff hb]
  constructor
  · rintro ⟨C,hc,h⟩
    apply necessary
    refine ⟨2*C,by linarith,?_⟩
    intro n hn y δ hy
    have hd := hy.pos
    have hc' := zero_lt_one.trans_le hc
    apply (h hn hd y (of_spacing hy)).trans
    have hu : 1 ≤ (δ⁻¹)^(n*e) := one_le_pow₀ ((one_le_inv₀ hd).mpr hy.le_one)
    have ht : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) hn.ne'
    apply (mul_le_mul_of_nonneg_left (show 1+(δ⁻¹)^(n*e) ≤ 2*(δ⁻¹)^(n*e) by linarith)
      (by positivity : 0 ≤ C^n*(n.factorial:ℝ)^q)).trans
    rw [mul_pow (2:ℝ),← mul_assoc]
    calc
      _ = 2*C^n*(n.factorial:ℝ)^q*(δ⁻¹)^(n*e) := by ring
      _ ≤ _ := by gcongr
  intro h
  exact ⟨cost (p*b) q,one_le_cost ..,fun {_} hn {_} hδ _ hs => sufficient h hn hδ hs⟩

theorem channel_iff (p : ℕ) : ChannelShell (hierarchy p) ↔ p ≤ 8 := by
  rw [channel_order]
  simp only [sharp _ _ _ _ one_ne_zero,mul_one]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨p,h,le_rfl⟩⟩

open ComponentData (Kernels WightmanAxioms)

/-- Strictness with the full cluster axiom on both sides. -/
theorem strict_clustered :
    ∃ (S : Distributions rank) (B : Kernels rank),
      Euclidean S ∧ OriginalGrowth S ∧ ShellGrowth S ∧ ¬ ChannelShell S ∧
      FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B := by
  obtain ⟨B,⟨d,w,g⟩,_⟩ := wightman 9
  exact ⟨hierarchy 9,B,euclidean 9,original 9,
    (shell_growth_iff (euclidean 9).basic).mpr (original 9),
    mt (channel_iff 9).mp (by decide),d,w,g⟩

end TensorOS.Gaussian
