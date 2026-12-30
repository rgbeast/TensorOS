module

public import TensorOS.PacketTranslation
public import TensorOS.ReflectionKernel

@[expose] public section

/-!
# Holomorphic continuation of a smeared Schwinger time gap

E0 is used through the continuity and linearity of each distribution
on zero-diagonal tests. No OS II growth across arities is needed for
this individual gap. The bound uses only the two diagonal norms at zero.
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
open scoped InnerProductSpace NNReal
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r}

def gap (S : Distributions r) : PairKernel (Packet r) :=
  fun a b t => translatedForm S a b (time t)

lemma gap_eq (S : Distributions r) (a b : Packet r) {t : ℝ} (ht : 0 ≤ t) :
    gap S a b t = reflectedForm S a (b.later t ht) :=
  translated_eq S a b (x := time t) (by rwa [time_time])

lemma gap_zero (S : Distributions r) (a b : Packet r) : gap S a b 0 = reflectedForm S a b := by
  rw [gap_eq S a b le_rfl,b.later_zero]

lemma gap_continuous (S : Distributions r) (a b : Packet r) :
    ContinuousOn (gap S a b) (Ici 0) :=
  (translated_continuous S a b).comp time_continuous.continuousOn
    fun t ht => show 0 ≤ time t 0 by rwa [time_time]

lemma gap_growth (S : Distributions r) (a b : Packet r) {t : ℝ} (ht : 0 < t) :
    Hankel.Polynomial (fun n => (gap S a b (n*t)).re) := by
  obtain ⟨C,d,hC,h⟩ := translated_growth S a b
  let u := backShift a.size b.size (time t)
  refine ⟨C*(1+‖u‖)^d,d,fun k hk => ?_⟩
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have he : time (k*t) ∈ halfSpace := by
    change 0 ≤ time _ 0
    rw [time_time]
    positivity
  refine (Complex.re_le_norm _).trans ((h _ he).trans ?_)
  rw [time_mul, backShift_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  change 1 + (k:ℝ) * ‖u‖ ≤ _
  linarith

theorem E2.hankel (e : E2 S) (et : E1a S) : ReflectionKernel (gap S) where
  positive := by
    intro α s a c
    let B (j : α) := (a j).1.later (a j).2 (a j).2.property
    obtain ⟨x,hx,h⟩ := e s B c
    refine ⟨x,hx,Eq.trans ?_ h⟩
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (conj (c i) * c j * ·)
      ((gap_eq S (a i).1 (a j).1 (add_nonneg (a i).2.property (a j).2.property)).trans
        (Packet.combine_time _ _ et _ _ (a i).2.property (a j).2.property).symm)
  continuous a := gap_continuous S a a
  growth a _ ht := gap_growth S a a ht

def reflectionNorm (S : Distributions r) (a : Packet r) := √(reflectedForm S a a).re

/-- A continuation of the original real smeared data, with a bound
uniform in complex time. The packets may involve different arities. -/
def GapBranch (S : Distributions r) (a b : Packet r) (G : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ G right ∧ (∀ t : ℝ, 0 < t → G t = gap S a b t) ∧
    ∀ z ∈ right, ‖G z‖ ≤ reflectionNorm S a * reflectionNorm S b

theorem E2.one_gap (e : E2 S) (et : E1a S) (a b : Packet r) :
    GapBranch S a b ((e.hankel et).continuation a b) := by
  let h := e.hankel et
  refine ⟨h.holomorphic a b,fun _ => h.real a b,fun z hz => ?_⟩
  simpa only [gap_zero, reflectionNorm] using h.norm_le a b hz

theorem E2.exists_gap (e : E2 S) (et : E1a S) (a b : Packet r) :
    ∃ G, GapBranch S a b G := ⟨_,e.one_gap et a b⟩

theorem GapBranch.unique {a b : Packet r} {G H : ℂ → ℂ} (h : GapBranch S a b G)
    (k : GapBranch S a b H) : EqOn G H right :=
  right_unique h.1 k.1 fun t ht => (h.2.1 t ht).trans (k.2.1 t ht).symm

end TensorOS
