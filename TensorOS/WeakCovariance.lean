module

public import TensorOS.Motions
public import TensorOS.Covariance

@[expose] public section

/-!
# Distributional E1 implies the tensor covariance law in the tube

The hypotheses on the Euclidean distributions use two independent tests
whose values obey the indicated relation. For a rank-zero species these
are the translation and rotation identities of OSReconstruction.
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
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F : AnalyticData.Family r}

def E1a (S : Distributions r) : Prop :=
  ∀ {n : ℕ} (i : Fin n → Index r) (v : Point) (f g : ZeroTest n),
    (∀ x, g.val x = f.val (fun k => x k + v)) → S i f = S i g

/-- Translation invariance and tensorial equivariance for SO(4).
The matrix acts on the input polarization at each index. -/
structure E1 (S : Distributions r) : Prop where
  translation : E1a S
  rotation : ∀ {n : ℕ} (i : Fin n → Index r) (U : Mat), Rotation U →
    ∀ f g : ZeroTest n, (∀ x, g.val x = f.val (fun k => U *ᵥ x k)) →
      (∑ b : Indices i, tensorEntry (liftMat U) i b * S (reindex i b) f) = S i g

theorem E1.affine (e : E1 S) (i : Fin n → Index r) {U : Mat} (h : Rotation U)
    (v : Point) (f : ZeroTest n) (hc : HasCompactSupport ⇑f.val)
    (hs : ∀ x ∈ tsupport ⇑f.val, Injective x) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * S (reindex i b) (push h v f hc hs)) =
      S i f := by
  let g := push h 0 f hc hs
  have hzero (x : Events n) : move U 0 x = fun k => U *ᵥ x k :=
    funext fun k => add_zero _
  have hg (x : Events n) : g.val (fun k => U *ᵥ x k) = f.val x := by
    simpa only [hzero] using! push_apply h 0 f hc hs x
  have ht (y : Events n) : g.val y = (push h v f hc hs).val (fun k => y k + v) := by
    obtain ⟨x,rfl⟩ := (motion h 0 n).surjective y
    change g.val (move U 0 x) = (push h v f hc hs).val (fun k => move U 0 x k + v)
    rw [hzero, hg]
    exact (push_apply h v f hc hs x).symm
  refine Eq.trans ?_ (e.rotation i U h g f fun x => (hg x).symm)
  exact Finset.sum_congr rfl fun b _ =>
    congrArg (tensorEntry (liftMat U) i b * ·) (e.translation _ v _ g ht)

structure OrderedDensity (S : Distributions r) (A : Schwinger r) : Prop where
  continuous : ∀ {n : ℕ} (i : Fin n → Index r), ContinuousOn (A i) (chronological n)
  pairing : ∀ {n : ℕ} (i : Fin n → Index r) (f : ZeroTest n), HasCompactSupport ⇑f.val →
    tsupport ⇑f.val ⊆ chronological n → S i f = ∫ x, A i x * f.val x

lemma Matches.density (h : Matches S F) (hf : Holomorphic F) :
    OrderedDensity S (euclideanTrace F) := ⟨hf.trace,h⟩

variable {Dens : Schwinger r}

lemma OrderedDensity.moved (hF : OrderedDensity S Dens) (i : Fin n → Index r)
    {U : Mat} (h : Rotation U) (v : Point) (f : ZeroTest n)
    (hc : HasCompactSupport ⇑f.val) (hs : ∀ x ∈ tsupport ⇑f.val, Injective x)
    (hm : ∀ x ∈ tsupport ⇑f.val, move U v x ∈ chronological n) :
    S i (push h v f hc hs) = ∫ x, Dens i (move U v x) * f.val x :=
  (hF.pairing i _ (push_compact h v f hc hs) (push_support h v f hc hs hm)).trans
    (push_pair h v f hc hs _)

theorem OrderedDensity.covariant (hF : OrderedDensity S Dens) (e : E1 S) :
    EuclideanCovariant Dens := by
  intro n U h v i x hx hy
  let V := chronological n ∩ move U v ⁻¹' chronological n
  have ho : IsOpen V := (chronological_open n).inter
    ((chronological_open n).preimage (contDiff_move U v).continuous)
  let A := fun b : Indices i => Dens (reindex i b) ∘ move U v
  let c := fun b : Indices i => tensorEntry (liftMat U) i b
  have hd (b : Indices i) : ContinuousOn (A b) V :=
    (hF.continuous _).comp (contDiff_move U v).continuous.continuousOn fun _ hz => hz.2
  have hu : ContinuousOn (fun y => ∑ b : Indices i, c b * A b y) V :=
    continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (hd b)
  refine recover ho (fun _ hz => chronological_injective hz.1) hu
    ((hF.continuous i).mono inter_subset_left) ?_ (show x ∈ V from ⟨hx,hy⟩)
  intro f hc hs
  have hs' : ∀ y ∈ tsupport ⇑f.val, Injective y :=
    fun _ hz => chronological_injective (hs hz).1
  have hm : ∀ y ∈ tsupport ⇑f.val, move U v y ∈ chronological n := fun _ hz => (hs hz).2
  have hi (b : Indices i) (_ : b ∈ Finset.univ) :=
    (pairing_integrable ho (hd b) hc hs).const_mul (c b)
  rw [← hF.pairing i f hc (hs.trans inter_subset_left), ← e.affine i h v f hc hs']
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, hF.moved _ h v f hc hs' hm]
  rfl

theorem E1.trace (e : E1 S) (hF : Matches S F) (hf : Holomorphic F) :
    EuclideanCovariant (euclideanTrace F) :=
  (hF.density hf).covariant e

/-- E1 and the ordered Wick pairing suffice. In particular no positivity,
permutation symmetry, clustering or Minkowski law is used at this step. -/
theorem E1.covariant (e : E1 S) (hF : Matches S F) (hf : Holomorphic F) :
    AnalyticData.Covariant F :=
  covariance hf (e.trace hF hf)

theorem E1.boundary {B : ComponentData.Kernels r} (e : E1 S) (hF : Matches S F)
    (h : AnalyticData.Represents F B) : ∀ n, ComponentData.CovariantAt B n :=
  h.covariant_iff.mp (e.covariant hF (fun _ => (h _).extension.holomorphic))

end TensorOS
