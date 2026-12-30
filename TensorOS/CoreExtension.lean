module

public import TensorOS.CorePatches

@[expose] public section

/-!
# Unique extension from compact to flat tests

The continuity argument is per component. No reflection, translation
or clustering hypothesis enters.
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

namespace TensorOS.CompactOS
open MeasureTheory Separated Metric
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}

variable {L : CoreForm n} {C : ℝ} {N : ℕ} {P : Data r}

theorem Bound.dominated (h : Bound L C N) (hc : 0 ≤ C)
    (k : ℕ) (hk : Integrable (fun y : Events n => (1+‖y‖)^(-(k:ℝ))))
    (f : CoreTest n) :
    ‖L f‖ ≤ ∫ y, envelope (C * 24^N) N k f y := by
  let D := C * 24^N
  have hd : 0 ≤ D := by unfold D; positivity
  let x : clear n → Events n := Subtype.val
  have ht (i : clear n) :
      ∃ (p : ContDiffBump (x i)) (b : ℝ),
        (∀ u : CoreTest n, tsupport ⇑u.val ⊆ tsupport ⇑p →
          ‖L u‖ ≤ b * ∫ y, ‖u.val y‖) ∧
        ∀ y ∈ tsupport ⇑p, b * ‖f.val y‖ ≤ envelope D N k f y := by
    obtain ⟨V,hV,b,hb,hg,he⟩ := h.localize hc (show Injective (x i) from i.property)
    obtain ⟨R,hR,hv⟩ := nhds_basis_closedBall.mem_iff.mp hV
    let p : ContDiffBump (x i) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
    have hp : tsupport ⇑p ⊆ V := by rw [p.tsupport_eq]; exact hv
    exact ⟨p,b,fun u hu => hg _ (hu.trans hp),fun y hy =>
      envelope_bound f k hd hb (he y (hp hy))⟩
  choose p b hb he using ht
  let U (i : clear n) := ball (x i) (p i).rIn
  have hu : tsupport ⇑f.val ⊆ ⋃ i, U i := by
    intro y hy
    let i : clear n := ⟨y,f.property.2 hy⟩
    exact mem_iUnion.mpr ⟨i,mem_ball_self (p i).rIn_pos⟩
  obtain ⟨s,hs⟩ := (show IsCompact (tsupport ⇑f.val) from f.property.1).elim_finite_subcover
    U (fun _ => isOpen_ball) hu
  exact patches x p b hb s f hs _ (hk.mul_const (D * cost N k f.val))
    (fun y => mul_nonneg (by positivity) (mul_nonneg hd (cost_pos _ _ _)))
    (fun i _ => he i)

theorem Bound.continuous (h : Bound L C N) (hc : 0 ≤ C) : Continuous L := by
  obtain ⟨k,hk⟩ := integrable_weight n
  let w := fun x : Events n => (1+‖x‖)^(-(k:ℝ))
  let b := fun f : CoreTest n => (∫ x, w x) * (C * 24^N * cost N k f.val)
  have hb : Continuous b := continuous_const.mul
    (continuous_const.mul ((cost_cont N k n).comp continuous_subtype_val))
  have hz : b 0 = 0 := by change _ * (C * 24^N * cost N k (0 : Test n)) = _; simp
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero]
  apply squeeze_zero_norm (fun f => ?_)
  · exact hz ▸ hb.tendsto 0
  have hs := h.dominated hc k hk f
  simp only [envelope,integral_mul_const] at hs
  exact hs

theorem extend_form (h : Continuous L) :
    ∃! U : ZeroTest n →L[ℂ] ℂ, ∀ f : CoreTest n, U (includeTest n f) = L f := by
  have : PolynormableSpace ℂ (Test n) :=
    (schwartz_withSeminorms ℂ (Events n) ℂ).toPolynormableSpace
  let F : CoreTest n →L[ℂ] ℂ := ⟨L,h⟩
  obtain ⟨W,hW⟩ := StrongDual.exists_extension (space n) F
  let U := W.comp (zeroDiagonal n).subtypeL
  exact ⟨U,fun f => hW f,fun _ hv => ext fun f => (hv f).trans (hW f).symm⟩

def UnitValue (P : Data r) := ∀ (i : Fin 0 → Index r) (f : CoreTest 0), P i f = f.val 0

theorem Growth.continuous (g : Growth P) (u : UnitValue P) (i : Fin n → Index r) :
    Continuous (P i) := by
  cases n with
  | zero =>
    have hb : Bound (P i) 1 0 := by
      intro δ R _ _ _ f _
      rw [u i f,Measure.volume_pi_eq_dirac (x := (0 : Events 0)),integral_dirac,pow_zero,
        one_mul,one_mul]
    exact hb.continuous zero_le_one
  | succ n =>
    obtain ⟨D,a,b,hD,h⟩ := g _ (finite_range fun j => (i j).1)
    exact Bound.continuous (h (Nat.succ_pos n) i (fun j => mem_range_self j)) (by positivity)

theorem extend_data (g : Growth P) (u : UnitValue P) :
    ∃! X : Distributions r, @Eq (Data r) (restrict X) P := by
  have hh (n : ℕ) (i : Fin n → Index r) := (extend_form (g.continuous u i)).exists
  choose X hx using hh
  have he : @Eq (Data r) (restrict (r := r) (fun {n} => X n)) P := by
    funext n i
    exact LinearMap.ext (hx n i)
  exact ⟨_,he,fun _ h => restrict_injective (h.trans he.symm)⟩

end TensorOS.CompactOS
