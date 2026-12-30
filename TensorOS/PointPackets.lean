module

public import TensorOS.HolomorphicStates

@[expose] public section

/-!
# Packet integrals for any realization of an ordered Gram kernel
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
open scoped InnerProductSpace
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {S : Distributions r} {A : Schwinger r}
    {x : Events n} {y : Events m} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure WordVectors (A : Schwinger r) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  state : Word r → H
  gram : ∀ a b, ⟪state a,state b⟫_ℂ = pointForm A a b

namespace WordVectors
variable (e : WordVectors A H)

def point (i : Fin n → Index r) (x : Events n) : H := by
  classical
  exact if hx : x ∈ positiveTimes n then e.state ⟨n,i,x,hx⟩ else 0

lemma point_eq (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    e.point i x = e.state ⟨n,i,x,hx⟩ := by
  unfold point
  rw [dite_eq_left hx]

lemma points (i : Fin n → Index r) (j : Fin m → Index r)
    (hx : x ∈ positiveTimes n) (hy : y ∈ positiveTimes m) :
    ⟪e.point i x,e.point j y⟫_ℂ = parity i * A (joined i j) (glue x y) := by
  rw [e.point_eq _ hx,e.point_eq _ hy,e.gram]
  rfl

lemma point_cont (h : OrderedDensity S A) (i : Fin n → Index r) (hx : x ∈ positiveTimes n) :
    ContinuousAt (e.point i) x := by
  apply VectorLimits.gram_continuousAt
  have hc := (h.continuous (joined i i)).continuousAt
    ((chronological_open _).mem_nhds (glue_ordered hx hx))
  refine (continuousAt_const (y := parity i) |>.mul
    (hc.comp (f := seam n n) (x := (x,x)) (seam n n).continuous.continuousAt)).congr ?_
  filter_upwards [((positiveTimes_open _).prod (positiveTimes_open _)).mem_nhds
    (x := (x,x)) ⟨hx,hx⟩] with p hp
  exact (e.points _ _ hp.1 hp.2).symm

def weightedPoint (a : Packet r) (x : Events a.size) := a.test x • e.point a.labels x

lemma weightedPoint_cont (h : OrderedDensity S A) (a : Packet r) : Continuous (e.weightedPoint a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ⇑a.test
  · exact a.test.continuous.continuousAt.smul (e.point_cont h _ (a.support hx))
  apply (continuousAt_const (y := (0 : H))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
  simp [weightedPoint,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ⇑a.test from hy)]

lemma weightedPoint_integrable (h : OrderedDensity S A) {a : Packet r} (ha : HasCompactSupport ⇑a.test) :
    Integrable (e.weightedPoint a) :=
  (e.weightedPoint_cont h a).integrable_of_hasCompactSupport
    (ha.smul_right (f' := e.point a.labels))

lemma weightedPoint_inner (a b : Packet r) (x : Events a.size)
    (y : Events b.size) :
    ⟪e.weightedPoint a x,e.weightedPoint b y⟫_ℂ =
      parity a.labels * (A (a.word b) (glue x y) * (a.pair b).val (glue x y)) := by
  change ⟪a.test x • e.point a.labels x,b.test y • e.point b.labels y⟫_ℂ = parity _ *
    (A (a.word b) (glue x y) * reflectedProduct _ _ (glue x y))
  rw [reflected_apply,first_glue,second_glue]
  by_cases hx : a.test x = 0
  · simp [hx]
  by_cases hy : b.test y = 0
  · simp [hy]
  rw [inner_smul_left,inner_smul_right,e.points _
    _ (a.support (subset_tsupport _ hx)) (b.support (subset_tsupport _ hy)),Packet.word]
  ring

variable [CompleteSpace H] {a b : Packet r} (h : OrderedDensity S A)

def smeared (a : Packet r) := ∫ x, e.weightedPoint a x

include h in
theorem smeared_inner (ha : HasCompactSupport ⇑a.test) (hb : HasCompactSupport ⇑b.test) :
    ⟪e.smeared a,e.smeared b⟫_ℂ = reflectedForm S a b := by
  let K (p : Events a.size × Events b.size) :=
    ⟪e.weightedPoint a p.1,e.weightedPoint b p.2⟫_ℂ
  have he : (∫ p, K p) = reflectedForm S a b := by
    rw [reflectedForm,h.pairing (a.word b) (a.pair b)
      (reflected_compact ha hb) (a.ordered b),← (seam_volume a.size b.size).integral_comp
      (seam a.size b.size).measurableEmbedding,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => e.weightedPoint_inner a b p.1 p.2)
  have hi := e.weightedPoint_integrable h (a := a) ha
  have hj := e.weightedPoint_integrable h (a := b) hb
  have hk : Integrable K (volume.prod volume) := by
    have ht := pairing_integrable (chronological_open _) (h.continuous (a.word b))
      (reflected_compact ha hb) (a.ordered b)
    exact (((seam_volume a.size b.size).integrable_comp_of_integrable ht).const_mul
      (parity a.labels)).congr (ae_of_all _ fun p => (e.weightedPoint_inner a b p.1 p.2).symm)
  rw [← he]
  change _ = ∫ p, K p ∂(volume.prod volume)
  rw [integral_prod _ hk]
  simp only [K,integral_inner hj]
  rw [smeared,← inner_conj_symm,← integral_inner hi,← integral_conj,smeared]
  exact integral_congr_ae (Eventually.of_forall (fun x => inner_conj_symm _ _))

end WordVectors

end TensorOS
