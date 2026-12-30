module

public import TensorOS.BoundedWords
public import TensorOS.PointBlocks
public import TensorOS.ProbeBounds

@[expose] public section

/-!
# Control of each fixed word length on a compact ordered chamber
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
open Gaps
namespace Sites
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {Λ : Set (Index r)} {A : Schwinger r} {R δ : ℝ}
variable {ι : Type} [Fintype ι] {i : Fin n → Index r} {p : Marks ι n}
open Metric

def chamber (n : ℕ) (δ R : ℝ) :=
  closedBall (0 : Events n) (R+n*(2*δ+2)) ∩
    {x : Events n | ∀ j k : Fin n, j < k → x j 0 + 2*δ ≤ x k 0}

lemma chamber_compact (n : ℕ) (δ R : ℝ) : IsCompact (chamber n δ R) := by
  apply (isCompact_closedBall _ _).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

lemma chamber_ordered (hd : 0 < δ) : chamber n δ R ⊆ chronological n := by
  intro x hx j k hj
  change x j 0 < x k 0
  linarith [hx.2 j k hj]

lemma config_chamber (hd : 0 < δ) (hr : 0 ≤ R) {x : Events n} (hx : ∀ j, ‖x j‖ ≤ R)
    {t : Fin n → ℝ} (ht : Safe δ t) (hb : ∀ j, t j ≤ n*(2*δ+2)) :
    config x t ∈ chamber n δ R := by
  constructor
  · rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    apply (norm_add_le _ _).trans
    refine add_le_add ((spatial_bound _).trans (hx j)) ((time_norm _).trans ?_)
    rw [abs_of_pos (hd.trans_le (ht.1 j))]
    exact hb j
  intro j k hj
  rw [config_time,config_time]
  exact ht.2 j k hj

theorem bounded_words (H : OrderedDensity S A) (et : E1a S) (hd : 0 < δ)
    (hΛ : Λ.Finite) (hr : 0 ≤ R) : (blocks H et hd Λ R).BoundedWords := by
  classical
  intro m
  let _ := hΛ.fintype
  have he (j : Fin m → Λ) : ∃ C : ℝ, ∀ x ∈ chamber m δ R, ‖A (Subtype.val ∘ j) x‖ ≤ C :=
    (chamber_compact m δ R).exists_bound_of_continuousOn
      ((H.continuous (Subtype.val ∘ j)).mono (chamber_ordered hd))
  choose C hc using he
  refine ⟨∑ j, |C j|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun a t ht hb => ?_⟩
  let j : Fin m → Λ := fun i => ⟨(a i).val.1,(a i).property.1⟩
  have hm := config_chamber hd hr (x := fun i => (a i).val.2) (fun i => (a i).property.2) ht hb
  exact (hc j _ hm).trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))

end Sites

end TensorOS
