module

public import TensorOS.TraceMotions

@[expose] public section

/-!
# From point transformations to the tensor distribution laws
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


namespace TensorOS.PointOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ}
variable {A : Schwinger r} {S : Distributions r}

/-- These predicates only inspect values on configurations of distinct points. -/
def Covariant (A : Schwinger r) :=
  ∀ {n : ℕ} {U : Mat}, Rotation U → ∀ (v : Point) (i : Fin n → Index r)
    {x : Events n}, Injective x →
      (∑ b : Indices i, tensorEntry (liftMat U) i b *
        A (reindex i b) (move U v x)) = A i x

def Permutation (A : Schwinger r) :=
  ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n → Index r)
    {x : Events n}, Injective x → A (i ∘ σ) (rearrange σ x) = A i x

def Regular (A : Schwinger r) := ∀ {n : ℕ} (i : Fin n → Index r), Moderate (A i)

def integrate (d : Regular A) : Distributions r := fun i => (d i).pair

variable (d : Regular A)

lemma evaluate (i : Fin n → Index r) (f : ZeroTest n) :
    integrate d i f = ∫ x, A i x * f.val x := (d i).pair_apply f

theorem ordered : OrderedDensity (integrate d) A :=
  ⟨fun i => (d i).continuous.mono (fun _ hx => chronological_injective hx),
    fun i f _ _ => evaluate d i f⟩

theorem normalized (u : ∀ i : Fin 0 → Index r, A i 0 = 1) :
    Normalized (integrate d) := by
  intro i f
  rw [evaluate,Measure.volume_pi_eq_dirac (x := (0 : Events 0)),integral_dirac,u,one_mul]

theorem Covariant.translation (h : Covariant A) (v : Point) (i : Fin n → Index r)
    {x : Events n} (hx : Injective x) : A i (move 1 v x) = A i x := by
  have h₁ : Rotation 1 := by simp [Rotation]
  have he : move 1 0 (move 1 v x) = move 1 v x := by funext j; simp [move]
  apply (h h₁ 0 i (move_clear h₁ v hx)).symm.trans
  rw [he]
  exact h h₁ v i hx

lemma translate (h : ∀ {n : ℕ} (v : Point) (i : Fin n → Index r) {x : Events n},
    Injective x → A i (move 1 v x) = A i x) : E1a (integrate d) := by
  intro n i v f g hg
  rw [evaluate,evaluate,
    ← integral_add_right_eq_self (fun x => A i x * f.val x) (fun _ => v)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : Injective x
  · have he : move 1 v x = x + fun _ => v := by funext j; simp [move]
    rw [hg,← he,h v i hx,he]
    rfl
  have hz := flat_value g (not_not.mp (mt off_diagonals.mp hx))
  have hz' : f.val (x + fun _ => v) = 0 := (hg x).symm.trans hz
  rw [hz',hz,mul_zero,mul_zero]

theorem invariance (et : E1a (integrate d)) (h : ∀ {n : ℕ} {U : Mat}, Rotation U →
    ∀ (i : Fin n → Index r) {x : Events n}, Injective x →
      (∑ b : Indices i, tensorEntry (liftMat U) i b *
        A (reindex i b) (move U 0 x)) = A i x) : E1 (integrate d) where
  translation := et
  rotation := by
    intro n i U hu f g hg
    let c := fun b : Indices i => tensorEntry (liftMat U) i b
    have hi (b : Indices i) (_ : b ∈ Finset.univ) :=
      ((d (reindex i b)).integrable f).const_mul (c b)
    simp only [evaluate,← integral_const_mul]
    rw [← integral_finsetSum _ hi,← (motion_volume hu 0 n).integral_comp
      (motion hu 0 n).measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with x
    have he : g.val x = f.val (move U 0 x) := by
      rw [hg]
      exact congrArg f.val (funext fun _ => (add_zero _).symm)
    simp only [he,← mul_assoc,← Finset.sum_mul]
    change (∑ b, c b * A (reindex i b) (move U 0 x)) * f.val (move U 0 x) = _
    by_cases hx : Injective x
    · exact congrArg (· * _) (h hu i hx)
    rw [← he,flat_value g (not_not.mp (mt off_diagonals.mp hx)),mul_zero,mul_zero]

theorem symmetry (h : Permutation A) : E3 (integrate d) := by
  intro n i σ f g hg
  rw [evaluate,evaluate,← (rearrange_volume σ).integral_comp
    (rearrange σ).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [hg]
  change _ * f.val ((rearrange σ).symm (rearrange σ x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  by_cases hx : Injective x
  · exact congrArg (· * f.val x) (h σ i hx)
  rw [flat_value f (not_not.mp (mt off_diagonals.mp hx)),mul_zero,mul_zero]

end TensorOS.PointOS
