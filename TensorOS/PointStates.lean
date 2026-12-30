module

public import TensorOS.Localization

@[expose] public section

/-!
# Removing the smearing in the reflection Hilbert space

Limits of the two-copy Gram kernel imply strong convergence. The
resulting vectors are independent of all choices of compact probes.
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
open scoped InnerProductSpace
open Reconstruction (MatrixPositive)
open EuclideanStates (Windows Sample)
open ComponentData (embed)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {F : AnalyticData.Family r}
    {a b : Word r}

lemma matrix_of_vectors {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : I → H) {K : I → I → ℂ} (h : ∀ i j, ⟪v i,v j⟫_ℂ = K i j) :
    MatrixPositive K := by
  intro α s p c
  exact Corr.gram (v ∘ p) (K := fun i j => K (p i) (p j)) (fun i j => (h _ _).symm) s c

namespace E2
variable (e : E2 S)

def reflectionSpace : EuclideanStates.ReflectionData (Packet r) := ⟨reflectedForm S,e⟩

abbrev Space := e.reflectionSpace.Hilbert

def vector (p : Packet r) : e.Space := e.reflectionSpace.vector p

lemma gram (p q : Packet r) : ⟪e.vector p,e.vector q⟫_ℂ = reflectedForm S p q :=
  e.reflectionSpace.inner _ _

include e

theorem hermitian (p q : Packet r) : conj (reflectedForm S p q) = reflectedForm S q p := by
  rw [← e.gram, ← e.gram, inner_conj_symm]

lemma strong (h : OrderedDensity S A) (p : a.Approximation) :
    Tendsto (e.vector ∘ p.packet) atTop (𝓝 (Reflection.limit (e.vector ∘ p.packet))) := by
  apply Reflection.KernelLimit.tends (z := pointForm A a a)
  refine (h.form_limit p p).congr' ?_
  filter_upwards with ij
  exact (e.gram _ _).symm

theorem inner_limit (h : OrderedDensity S A) (p : a.Approximation) (q : b.Approximation) :
    ⟪Reflection.limit (e.vector ∘ p.packet),Reflection.limit (e.vector ∘ q.packet)⟫_ℂ =
      pointForm A a b := by
  refine tendsto_nhds_unique ((e.strong h p).inner (e.strong h q)) ?_
  refine ((h.form_limit p q).comp tendsto_atTop_diagonal).congr' ?_
  filter_upwards with k
  exact (e.gram _ _).symm

def state (a : Word r) : e.Space := Reflection.limit (e.vector ∘ a.approximation.packet)

theorem point_inner (h : OrderedDensity S A) (a b : Word r) :
    ⟪e.state a,e.state b⟫_ℂ = pointForm A a b :=
  e.inner_limit h _ _

theorem state_limit (h : OrderedDensity S A) (p : a.Approximation) :
    Tendsto (fun k => e.vector (p.packet k)) atTop (𝓝 (e.state a)) := by
  have he : e.state a = Reflection.limit (e.vector ∘ p.packet) := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    unfold state
    rw [inner_sub_left, inner_sub_right, inner_sub_right, e.inner_limit h, e.inner_limit h,
      e.inner_limit h, e.inner_limit h]
    simp
  rw [he]
  exact e.strong h p

theorem point_positive (h : OrderedDensity S A) : MatrixPositive (pointForm A) :=
  matrix_of_vectors e.state (e.point_inner h)

end E2

def ofChamber (i : Fin n → Index r) (x : Points n) (hx : x ∈ JointVacuum.chamber n) : Word r :=
  ⟨n,i,(Forward.asFour n).symm x, positiveTimes_iff.mpr
    (by rw [ContinuousLinearEquiv.apply_symm_apply];exact hx)⟩

def sampleWord {V : Windows (Index r)} (s : Sample V) : Word r :=
  ofChamber s.2.1 (embed s.2.2.val) ((V _).inside s.2.2.property)

lemma trace_form (F : AnalyticData.Family r) (a b : Word r) :
    pointForm (euclideanTrace F) a b =
      ComponentData.reflectionPhase a.labels b.labels * F (joined a.labels b.labels)
        (Forward.reflectedPoint (Lists.Cut.atLength _ _)
          (Forward.asFour _ a.config) (Forward.asFour _ b.config)) := by
  rw [pointForm,euclideanTrace,← mul_assoc, reflection_factors, wick_asFour,asFour_glue]
  rfl

lemma trace_entry (F : AnalyticData.Family r) {V : Windows (Index r)} (s t : Sample V) :
    pointForm (euclideanTrace F) (sampleWord s) (sampleWord t) = AnalyticData.entry F s t := by
  rw [trace_form]
  simp only [sampleWord,ofChamber]
  rfl

theorem E2.positive (e : E2 S) (h : Matches S F) (hf : Holomorphic F)
    (V : Windows (Index r)) : AnalyticData.Positive F V := by
  apply (Reconstruction.matrix_countable _).mp
  exact matrix_of_vectors (e.state ∘ sampleWord (V := V)) fun s t =>
    (e.point_inner (h.density hf) _ _).trans (trace_entry F s t)

end TensorOS
