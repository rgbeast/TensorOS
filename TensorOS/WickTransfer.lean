module

public import TensorOS.WickBlocks
public import TensorOS.WickPositive

@[expose] public section

/-!
# The Gaussian reflection argument with arbitrary internal pairings

Only the cross kernel needs positivity. Real internal entries on the
left and right enter separately as scalar factors.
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

variable {I J : Type} {D : J → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
  {K : I → I → ℝ} (x : ∀ a, D a → I) (A : ∀ a, D a → D a → ℝ)

def links (K : I → I → ℝ) (a b : J) (i : D a) (j : D b) := K (x a i) (x b j)

abbrev Stage (D : J → Type) := Σ a : J, D a → Bool

def mixed (K : I → I → ℝ) (p q : Stage D) := cross (links x K p.1 q.1) p.2 q.2

omit [∀ a, DecidableEq (D a)] in
lemma cross_positive (h : Positive K) : Positive (mixed x K) :=
  Positive.aggregate (K := K) h (J := Stage D) (D := fun p => D p.1)
    (fun p i => x p.1 i) (fun p i => bit (p.2 i))

omit [∀ a, DecidableEq (D a)] in
lemma exponential_positive (h : Positive K) (t : ℝ) :
    Positive (fun p q => Real.exp (t^2 * mixed x K p q)) :=
  Positive.exp (K := fun p q => t^2 * mixed x K p q)
    (Positive.scaled (K := mixed x K) (cross_positive x h) (sq_nonneg t))

lemma stencil_positive (h : Positive K) (t : ℝ) :
    Positive (fun a b => stencil (block (A a) (A b) (links x K a b)) t) := by
  have heq (a b : J) := block_stencil (A a) (A b) (links x K a b) t
  simp only [heq]
  intro α s p c
  exact Positive.aggregate (K := fun p q => Real.exp (t^2 * mixed x K p q))
    (exponential_positive x h t) (D := fun a => D a → Bool)
    (fun a m => ⟨a,m⟩) (fun a => multiplier t (A a)) s p c

theorem blocks_positive (h : Positive K) :
    Positive (fun a b => moment (block (A a) (A b) (links x K a b))) := by
  intro α s a c
  refine MatrixPositive.limit
    (K := fun a b => (moment (block (A a) (A b) (links x K a b)) : ℂ)) (L := 𝓝[>] (0:ℝ))
    (B := fun t a b => (stencil (block (A a) (A b) (links x K a b)) t : ℂ))
    (Eventually.of_forall fun t => stencil_positive x A h t) ?_ s a c
  exact fun a b => Complex.continuous_ofReal.continuousAt.tendsto.comp (stencil_limit _)

end TensorOS.Gaussian
