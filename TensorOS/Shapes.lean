module

public import TensorOS.Cube
public import TensorOS.SeamEstimate
public import TensorOS.FrequencyFrame

@[expose] public section

/-!
# A normalized compact probe and its rotated and reflected versions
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
namespace Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s m k N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}

def amplitude := Real.exp 2 ^ 4
def rate (w : ℝ) (N : ℕ) := 256*w⁻¹*((N:ℝ)+1)^3
def budget (w : ℝ) (N n : ℕ) := 1 + n * rate w N

lemma amplitude_one : 1 ≤ amplitude := one_le_pow₀ (Real.one_le_exp (by norm_num))

lemma rate_pos (hw : 0 < w) (N : ℕ) : 0 < rate w N := by unfold rate; positivity

lemma budget_one (hw : 0 < w) (N n : ℕ) : 1 ≤ budget w N n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (rate_pos hw N).le)

structure Shape (w : ℝ) where
  f : Point → ℂ
  smooth : ContDiff ℝ ∞ f
  zero : f 0 = 1
  radius : Radius f (4*w)
  cap : ∀ N, Cap f amplitude (rate w N) N

namespace Shape
variable (p : Shape w)

def reflected : Shape w where
  f x := conj (p.f (reflect x))
  smooth := Complex.conjCLE.contDiff.comp (p.smooth.comp reflect.contDiff)
  zero := by simp [p.zero]
  radius := by
    intro x hx
    have hu := tsupport_comp_subset (g := conj) (map_zero conj) (p.f ∘ reflect) hx
    have he := reflect_contract (reflect x)
    rw [reflect_twice] at he
    exact he.trans (p.radius _ (tsupport_comp_subset_preimage p.f reflect.continuous hu))
  cap N := ((p.cap N).contract p.smooth reflect.toContinuousLinearMap reflect_contract).conjugate

def rotated (hw : 0 < w) (hu : Rotation U) : Shape w where
  f x := Probe.window w 0 (Uᵀ *ᵥ x)
  smooth := (Probe.window_smooth w 0).comp (toLin' Uᵀ).toContinuousLinearMap.contDiff
  zero := by simp
  radius := by
    intro x hx
    have hv : Uᵀ *ᵥ x ∈ tsupport (Probe.window w 0) :=
      tsupport_comp_subset_preimage (Probe.window w 0) (toLin' Uᵀ).continuous_of_finiteDimensional hx
    have hb : ‖Uᵀ *ᵥ x‖ ≤ w := by simpa using Probe.window_support hw 0 hv
    have he := hu.mul_bound (Uᵀ *ᵥ x)
    rw [mulVec_mulVec,mul_eq_one_comm.mp hu.1,one_mulVec] at he
    exact he.trans (by gcongr)
  cap N := by
    let A := (toLin' Uᵀ).toContinuousLinearMap
    have hA : ‖A‖ ≤ 4 := A.opNorm_le_bound (by norm_num) hu.transpose.mul_bound
    have he := (Probe.window_cap hw 0 N).comp (Probe.window_smooth w 0) A hA
    rw [show 64*w⁻¹*((N:ℝ)+1)^3 * 4 = rate w N by unfold rate; ring] at he
    exact he

def basic (hw : 0 < w) := rotated hw (show Rotation 1 by simp [Rotation])

def probe (x y : Events n) : ℂ := ∏ i, p.f (y i - x i)

lemma probe_smooth (x : Events n) : ContDiff ℝ ∞ (p.probe x) :=
  contDiff_prod (f := fun i (y : Events n) => p.f (y i - x i))
    fun i _ => p.smooth.comp ((contDiff_apply ℝ (fun _ => Point) i).sub contDiff_const)

@[simp] lemma center (x : Events n) : p.probe x x = 1 := by simp [probe,p.zero]

lemma near {x y : Events n} (hy : y ∈ tsupport (p.probe x)) (i : Fin n) :
    ‖y i - x i‖ ≤ 4*w := by
  apply p.radius
  have hc : Continuous (fun z : Events n => z i - x i) :=
    (continuous_apply i).sub continuous_const
  refine tsupport_comp_subset_preimage p.f hc (a := y) ?_
  apply closure_minimal _ (isClosed_tsupport _) hy
  intro z hz
  exact subset_closure (fun he => hz (Finset.prod_eq_zero (Finset.mem_univ i) he))

lemma probe_radius {x : Events n} (hw : 0 < w) (hx : ∀ i, ‖x i‖ ≤ R) (hr : 0 ≤ R) :
    Radius (p.probe x) (R + 4*w) := by
  intro y hy
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_assoc] using
    (norm_add_le _ _).trans (add_le_add (hx i) (p.near hy i))

lemma probe_compact (hw : 0 < w) (x : Events n) : HasCompactSupport (p.probe x) := by
  apply (isCompact_closedBall 0 (‖x‖+4*w)).of_isClosed_subset (isClosed_tsupport _)
  exact fun y hy => by simpa using p.probe_radius hw (norm_le_pi_norm x) (norm_nonneg _) y hy

lemma probe_cap (hw : 0 < w) (x : Events n) (hn : n ≤ k) (N : ℕ) :
    Cap (p.probe x) (amplitude^n) (budget w N k) N := by
  let u := fun i (y : Events n) => p.f (y i - x i)
  have hs (i) : ContDiff ℝ ∞ (u i) :=
    p.smooth.comp ((contDiff_apply ℝ (fun _ => Point) i).sub contDiff_const)
  have h (i) : Cap (u i) amplitude (rate w N) N :=
    ((p.cap N).sub (x i)).contract (p.smooth.comp (contDiff_id.sub contDiff_const))
      (ContinuousLinearMap.proj i : Events n →L[ℝ] Point) (fun y => norm_le_pi_norm y i)
  have ht := Cap.prod Finset.univ hs h
  rw [Finset.card_univ,Fintype.card_fin] at ht
  have := rate_pos hw N
  exact ht.weaken (by positivity) le_rfl
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) this.le).trans
      (le_add_of_nonneg_left zero_le_one)) le_rfl

end Shape
end Local

end TensorOS
