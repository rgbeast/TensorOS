module

public import TensorOS.GlueDensity

@[expose] public section

/-!
# From OS II to a density estimate at an ordered configuration

A Hahn–Banach extension is used only to integrate Schwartz tests multiplied
by a cutoff. The resulting local values are uniquely determined by the
original zero-diagonal distributions.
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
open MeasureTheory
open Residual (waves waves_re)
namespace Local
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {s k m N M : ℕ}
  {α β γ R B C D L h : ℝ}
variable {w q d τ : ℝ} {U : Mat}
variable {T : Set Tag} {p : ℕ} {x : Events n} {i : Fin n → Index r}

lemma Patch.positive (hx : Patch x w R) : x ∈ chronological n :=
  hx.ordered (Shape.basic hx.width) (subset_tsupport _ (by simp))

lemma exists_patch (hx : x ∈ chronological n) : ∃ w R, Patch x w R := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i < j → x i 0 + 16*t ≤ x j 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have h₀ : x i 0 + 16*0 < x j 0 := by simpa using hx hij
      have hc : Continuous (fun t : ℝ => x i 0 + 16*t) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
      exact fun _ => ht.le
    exact Eventually.of_forall fun _ hh => (hij hh).elim
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨w,⟨hw,hl⟩,hu⟩ := ((hpos.and hs).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨w,max 1 ‖x‖,hw,le_of_lt hl,le_max_left _ _,
    fun i => (norm_le_pi_norm _ _).trans (le_max_right _ _),hu⟩

lemma extension_exists (F : ZeroTest n →L[ℂ] ℂ) :
    ∃ W : Form n, ∀ f : ZeroTest n, W f.val = F f := by
  have : PolynormableSpace ℂ (Test n) :=
    (schwartz_withSeminorms ℂ (Events n) ℂ).toPolynormableSpace
  exact StrongDual.exists_extension (zeroDiagonal n) F

def extension (F : ZeroTest n →L[ℂ] ℂ) := (extension_exists F).choose

lemma extension_apply (F : ZeroTest n →L[ℂ] ℂ) (f : ZeroTest n) :
    extension F f.val = F f := (extension_exists F).choose_spec f

def cutoff (hw : 0 < w) (x : Events n) : Test n :=
  let p := Shape.basic hw
  (p.probe_compact hw x).toSchwartzMap (p.probe_smooth x)

lemma cutoff_nonneg (hw : 0 < w) (x y : Events n) :
    ∃ t : ℝ, 0 ≤ t ∧ cutoff hw x y = t := by
  have h (i : Fin n) : ∃ t : ℝ, 0 ≤ t ∧ (Shape.basic hw).f (y i - x i) = t :=
    Probe.cube_nonneg _
  choose t ht he using h
  refine ⟨∏ i, t i,Finset.prod_nonneg (fun i _ => ht i),?_⟩
  change (Shape.basic hw).probe x y = _
  simp [Shape.probe,he]

def cutMode (hx : Patch x w R) (v : Frequencies n) : ZeroTest n :=
  ⟨modes (cutoff hx.width x) v,flat_off (by
    intro z hz
    apply chronological_injective
    apply hx.ordered (Shape.basic hx.width)
    exact tsupport_mul_subset_right (f := fun z => Complex.exp (waves (flat n) v z))
      (g := (Shape.basic hx.width).probe x) hz)⟩

theorem local_mask (g : WindowGrowth S (components r T) (2*n) s α β γ)
    (unit : Normalized S) (et : E1 S) (e : E2 S) (hp : ∀ t ∈ T, r t ≤ p)
    (hn : 0 < n) (hx : Patch x w R) (hi : ∀ j, i j ∈ components r T) :
    ∃ a : Mask (extension (S i)), a.χ x = 1 ∧
      ‖a.A x‖ ≤ (coefficient α β γ w R s p n * π^4)^n := by
  let χ := cutoff hx.width x
  have hb (v : Frequencies n) :
      ‖reading (extension (S i)) χ v‖ * (1+‖waves (flat n) v‖)^(8*n) ≤
        coefficient α β γ w R s p n ^ n := by
    change ‖extension (S i) (cutMode hx v).val‖ * _ ≤ _
    rw [extension_apply]
    exact g.wave_decay unit et e hp hn hx i hi (waves_re (flat n) v) (fun _ => rfl)
  obtain ⟨A,hc,ha,h⟩ := continuous_density _ _ hb
  exact ⟨⟨χ,χ.smooth',cutoff_nonneg hx.width x,A,hc,fun f _ => h f⟩,
    (Shape.basic hx.width).center x,ha x⟩

end Local

end TensorOS
