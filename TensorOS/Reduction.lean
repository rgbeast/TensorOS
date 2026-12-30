module

public import TensorOS.Cluster

@[expose] public section

/-!
# A conditional reduction to tube reconstruction and locality

The conditions left in this reduction are explicit. A regular family
on the full difference tubes must reproduce the ordered Euclidean
distributions. Its adjacent spacelike jumps must vanish. Neither
condition follows from the one-gap theorem alone.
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
open EuclideanStates (Windows allTimes)
open JointVacuum (chamber spatially lattice)
open ComponentData (embed Kernels WightmanAxioms TestPacket)
open AnalyticData (Regular Represents Local)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {F G : AnalyticData.Family r}

lemma chamber_cluster (h : E4 S) (e : E2 S) (et : E1a S)
    (hd : OrderedDensity S (euclideanTrace F)) (i : Fin n → Index r)
    {x y : Points n} (hx : x ∈ chamber n) (hy : y ∈ chamber n) :
    Tendsto (fun k => F (joined i i)
      (Forward.reflectedPoint (Lists.Cut.atLength n n) x (spatially y (lattice k))))
      atTop (𝓝 (conj (F i (Forward.wick x)) * F i (Forward.wick y))) := by
  let a := ofChamber i x hx
  let b := ofChamber i y hy
  have he (k : ℕ) :
      pointForm (euclideanTrace F) a (b.across (lattice k)) =
        ComponentData.reflectionPhase i i * F (joined i i)
          (Forward.reflectedPoint (Lists.Cut.atLength n n) x (spatially y (lattice k))) := by
    rw [trace_form, Word.across_config]
    simp only [a,b,ofChamber]
    rfl
  have hl := h.points e et hd a b
  simp_rw [he] at hl
  have hm : conj (euclideanTrace F a.labels a.config) * euclideanTrace F b.labels b.config =
      ComponentData.reflectionPhase i i * (conj (F i (Forward.wick x)) * F i (Forward.wick y)) := by
    simp only [euclideanTrace,wick_asFour,a,b,ofChamber,ContinuousLinearEquiv.apply_symm_apply,
      map_mul,factors,map_prod,ComponentData.reflectionPhase]
    exact mul_mul_mul_comm _ _ _ _
  rw [hm] at hl
  simpa only [inv_mul_cancel_left₀ (ComponentData.reflectionPhase_ne i i)] using!
    hl.const_mul (ComponentData.reflectionPhase i i)⁻¹

theorem E4.spatial (h : E4 S) (e : E2 S) (et : E1a S) (hm : Matches S F)
    (hf : Holomorphic F) (V : Windows (Index r)) : AnalyticData.Spatial F V :=
  fun i p q => chamber_cluster h e et (hm.density hf) i
    ((V _).inside p.property) ((V _).inside q.property)

/-- The Euclidean assumptions used by this reduction. Permutation
symmetry is expected to enter the separate proof of locality. -/
structure Input (S : Distributions r) : Prop where
  normalized : Normalized S
  invariance : E1 S
  positive : E2 S
  cluster : E4 S

/-- A family of tempered boundary values of an ordered Wick pairing. -/
def Boundary (S : Distributions r) (B : Kernels r) :=
  ∃ F : AnalyticData.Family r, Matches S F ∧ Represents F B

lemma represented_holomorphic {B : Kernels r} (h : Represents F B) : Holomorphic F :=
  fun i => (h i).extension.holomorphic

/-- The boundary is unique even across choices of the holomorphic family. -/
theorem Boundary.unique {B C : Kernels r} (h : Boundary S B) (k : Boundary S C) : @B = @C := by
  obtain ⟨F,hF,hB⟩ := h
  obtain ⟨G,hG,hC⟩ := k
  funext n i
  exact (hB i).extension.boundary_unique (hC i).extension
    (hF.unique hG (represented_holomorphic hB) (represented_holomorphic hC) i)

theorem Input.analytic (h : Input S) (hm : Matches S F) (hr : Regular F)
    (hl : Local F) (V : Windows (Index r)) : AnalyticData.Axioms F V := by
  have hf : Holomorphic F := represented_holomorphic (AnalyticData.Regular.represents hr)
  exact ⟨hr,hm.normalized hf h.normalized,h.invariance.covariant hm hf,hl,
    E2.positive h.positive hm hf V,E4.spatial h.cluster h.positive h.invariance.translation hm hf V⟩

theorem Input.reconstruct (h : Input S) (hm : Matches S F) (hr : Regular F) (hl : Local F) :
    ∃! B : Kernels r, Boundary S B ∧ WightmanAxioms B := by
  have ha := h.analytic hm hr hl (fun {_} _ => allTimes _)
  have hb : Boundary S (AnalyticData.Regular.boundary hr) :=
    ⟨F,hm,AnalyticData.Regular.represents hr⟩
  exact ⟨_,⟨hb,ha.boundary⟩,fun _ hk => Boundary.unique hk.1 hb⟩

theorem Input.operators (h : Input S) (hm : Matches S F) (hr : Regular F) (hl : Local F) :
    ∃ X : OperatorTheory.System r, Represents F X.kernels ∧ X.domain = X.borchers ∧
      (∀ (a : TestPacket r) (x : X.domain), X.joint x a.labels a.test ∈ X.domain) ∧
      ∀ Y : OperatorTheory.System r, Y.Matches X.kernels →
        ∃! U : X.E ≃ₗᵢ[ℂ] Y.E, X.Intertwines Y U :=
  (h.analytic hm hr hl (fun {_} _ => allTimes _)).reconstruction

end TensorOS
