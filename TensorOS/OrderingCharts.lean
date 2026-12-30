module

public import TensorOS.UniformProjection
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Ordering charts from rotations and permutations

Every distinct tuple belongs to a chart where all time gaps control
the original minimum separation, up to an arity-dependent factor.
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
namespace Separated
variable {n : ℕ} {x : Events n} {δ : ℝ}

structure Chart (n : ℕ) where
  matrix : Mat
  proper : Rotation matrix
  perm : Equiv.Perm (Fin n)

namespace Chart
variable (p : Chart n)

def place (x : Events n) := rearrange p.perm (move p.matrix 0 x)
def patch : Set (Events n) := p.place ⁻¹' chronological n

lemma place_apply (x : Events n) (j : Fin n) :
    p.place x j = p.matrix *ᵥ x (p.perm j) := add_zero _

lemma place_cont : Continuous p.place :=
  (rearrange p.perm).continuous.comp (contDiff_move _ _).continuous

lemma patch_open : IsOpen p.patch := (chronological_open _).preimage p.place_cont

lemma clear : p.patch ⊆ Separated.clear n := by
  intro x hx i j hij
  have he := chronological_injective (x := p.place x) hx
  have h : p.perm.symm i = p.perm.symm j := by
    apply he
    rw [place_apply,place_apply,p.perm.apply_symm_apply,p.perm.apply_symm_apply,hij]
  exact p.perm.symm.injective h

lemma bound (x : Events n) : ‖p.place x‖ ≤ 4 * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [place_apply]
  exact (p.proper.mul_bound _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

def ordered (δ : ℝ) (y : Events n) : Prop :=
  ∀ i j : Fin n, i < j → δ ≤ y j 0 - y i 0

lemma ordered.strict {y : Events n} (h : ordered δ y) (hd : 0 < δ) :
    y ∈ chronological n := fun _ _ hij => sub_pos.mp (hd.trans_le (h _ _ hij))

lemma ordered.margin {y : Events n} (h : ordered δ y) :
    Forward.Margin (afterFirst n) δ (Forward.imagPart (wick y)) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      rw [wick_asFour,Forward.wick_margin,Multi.delta_first,Multi.gaps_succ,Prod.fst_sub]
      exact h _ _ i.castSucc_lt_succ

theorem uniform_order (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (x : Events n) (δ : ℝ), Spacing x δ →
      ∃ p : Chart n, ordered (c*δ) (p.place x) := by
  obtain ⟨c,hc,hu,h⟩ := uniform (Fin n × Fin n)
  refine ⟨c,hc,hu,fun x δ hx => ?_⟩
  obtain ⟨U,hU,he⟩ := h (fun k => x k.1 - x k.2)
  let t (j : Fin n) := (U *ᵥ x j) 0
  let σ := Tuple.sort t
  let q : Chart n := ⟨U,hU,σ⟩
  refine ⟨q,fun i j hij => ?_⟩
  have hm : t (σ i) ≤ t (σ j) := Tuple.monotone_sort t hij.le
  have hh := (mul_le_mul_of_nonneg_left (hx.pair _ _ (σ.injective.ne hij.ne')) hc.le).trans
    (he (σ j,σ i))
  rw [mulVec_sub,Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr hm)] at hh
  rw [place_apply,place_apply]
  exact hh

theorem cover (x : Events n) (hx : Injective x) : ∃ p : Chart n, x ∈ p.patch := by
  obtain ⟨δ,hd,_⟩ := pick hx
  obtain ⟨c,hc,_,h⟩ := uniform_order n
  obtain ⟨q,hq⟩ := h x δ hd
  exact ⟨q,hq.strict (mul_pos hc hd.pos)⟩

end Chart
end Separated

end TensorOS
