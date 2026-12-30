module

public import TensorOS.Windows

@[expose] public section

/-!
# A nonzero compact Gevrey probe at any scale in four dimensions

The products below use the supremum norm on time-first coordinates.
The construction gives explicit control under small rescalings.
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
open scoped ContDiff
open Metric
namespace Probe

def cube (u : Point) := ∏ i, axis (u i)

lemma cube_smooth : ContDiff ℝ ∞ cube :=
  contDiff_prod (f := fun i (x : Point) => axis (x i))
    fun i _ => axis_smooth.comp (contDiff_apply ℝ (fun _ => ℝ) i)

@[simp] lemma cube_zero : cube 0 = 1 := by simp [cube]

lemma cube_nonneg (u : Point) : ∃ r : ℝ, 0 ≤ r ∧ cube u = r := by
  choose v hv he using fun i => axis_nonneg (u i)
  exact ⟨_,Finset.prod_nonneg (s := Finset.univ) (f := v) (fun i _ => hv i),by simp [cube,he]⟩

lemma cube_support {u : Point} (hu : cube u ≠ 0) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (axis_support (x := u i) fun h => hu (Finset.prod_eq_zero (Finset.mem_univ i) h)).le

lemma cap_four {B L : ℝ} {N : ℕ} {f : Fin 4 → Point → ℂ}
    (hs : ∀ i, ContDiff ℝ ∞ (f i)) (h : ∀ i, Cap (f i) B L N) :
    Cap (fun x => ∏ i, f i x) (B ^ 4) (4*L) N := by
  have ht := Cap.prod Finset.univ hs h
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using ht

lemma cap_single {B L : ℝ} {N : ℕ} {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (h : Cap f B L N)
    (i : Fin 4) : Cap (fun u : Point => f (u i)) B L N :=
  h.contract hs (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ) (fun u => norm_le_pi_norm u i)

lemma smooth_single {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (fun u : Point => f (u i)) := hs.comp (contDiff_apply ℝ (fun _ => ℝ) i)

lemma cube_cap (N : ℕ) : Cap cube (Real.exp 2 ^ 4) (64*((N:ℝ)+1)^3) N := by
  let f := fun i (u : Point) => axis (u i)
  have hs (i) : ContDiff ℝ ∞ (f i) := smooth_single axis_smooth i
  have h (i) : Cap (f i) (Real.exp 2) (16*((N:ℝ)+1)^3) N :=
    cap_single axis_smooth (axis_cap N) i
  have he : (4:ℝ) * (16 * ((N:ℝ)+1)^3) = 64 * ((N:ℝ)+1)^3 :=
    (mul_assoc _ _ _).symm.trans (congrArg (· * ((N:ℝ)+1)^3) (show (4:ℝ)*16=64 by norm_num))
  exact (congrArg (fun L => Cap cube (Real.exp 2 ^ 4) L N) he).mp (cap_four hs h)

def window (w : ℝ) (c u : Point) := cube (w⁻¹ • (u-c))

lemma window_smooth (w : ℝ) (c : Point) : ContDiff ℝ ∞ (window w c) :=
  cube_smooth.comp (show ContDiff ℝ ∞ (fun u : Point => w⁻¹ • (u-c)) by fun_prop)

@[simp] lemma window_center (w : ℝ) (c : Point) : window w c c = 1 := by simp [window]

lemma window_support {w : ℝ} (hw : 0 < w) (c : Point) :
    tsupport (window w c) ⊆ closedBall c w := by
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  have he := cube_support (u := w⁻¹ • (u-c)) hu
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hw,mul_one] at he
  rwa [mem_closedBall,dist_eq_norm]

lemma window_compact {w : ℝ} (hw : 0 < w) (c : Point) : HasCompactSupport (window w c) :=
  (isCompact_closedBall c w).of_isClosed_subset (isClosed_tsupport _) (window_support hw c)

lemma window_cap {w : ℝ} (hw : 0 < w) (c : Point) (N : ℕ) :
    Cap (window w c) (Real.exp 2 ^ 4) ((64*w⁻¹)*((N:ℝ)+1)^3) N := by
  let D := w⁻¹ • ContinuousLinearMap.id ℝ Point
  have hn : ‖D‖ ≤ w⁻¹ := D.opNorm_le_bound (by positivity) fun u => by
    change ‖w⁻¹ • u‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [mul_right_comm]
  exact ((cube_cap N).comp cube_smooth D hn).sub c

lemma window_gevrey {R w : ℝ} (hw : 0 < w) (hR : Real.exp 2 ^ 4 ≤ R) (hr : 64*w⁻¹ ≤ R)
    (c : Point) : Gevrey (window w c) R 3 :=
  fun N => (window_cap hw c N).enlarge hR ((by positivity : (0:ℝ) ≤ Real.exp 2 ^ 4).trans hR)
    (by positivity) (mul_le_mul_of_nonneg_right hr (by positivity))

variable {Tag : Type} {r : Tag → ℕ} {δ w : ℝ}

def atom (i : Index r) (c : Point) (hw : 0 < w) (hc : |c 0| + w < δ) : Atom r δ where
  label := i
  test := window w c
  smooth := window_smooth w c
  compact := window_compact hw c
  inside := by
    intro u hu
    have hs := mem_closedBall.mp (window_support hw c hu)
    rw [dist_eq_norm] at hs
    have hh := (norm_le_pi_norm (u-c) 0).trans hs
    rw [Pi.sub_apply,Real.norm_eq_abs] at hh
    have he := abs_add_le (c 0) (u 0 - c 0)
    rw [add_sub_cancel] at he
    linarith

lemma atom_mem {L : Set (Index r)} {i : Index r} (hi : i ∈ L) (c : Point)
    (hw : 0 < w) (hc : |c 0| + w < δ) {R : ℝ} (hR : Real.exp 2 ^ 4 ≤ R)
    (hr : 64*w⁻¹ ≤ R) (hv : ‖c‖ + w ≤ R) :
    atom i c hw hc ∈ Atom.probes L δ R 3 := by
  refine ⟨hi,fun u hu => ?_,window_gevrey hw hR hr c⟩
  have he := mem_closedBall.mp (window_support hw c hu)
  have ht := norm_add_le (u-c) c
  rw [sub_add_cancel] at ht
  rw [dist_eq_norm] at he
  linarith

end Probe

end TensorOS
