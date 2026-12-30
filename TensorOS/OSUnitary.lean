module

public import TensorOS.PhysicalStates
public import TensorOS.Reduction

@[expose] public section

/-!
# Unitary identification of the original packet quotient with the physical space

Point states are total on both sides. The map is fixed by the ordered
Wick identity and works for an arbitrary generating tensor multiplet.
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
namespace Physical
open scoped InnerProductSpace
open Fields (basis)
open ComponentData (Kernels WightmanAxioms)
open EuclideanStates (Sample Windows configuration)
open Multi (Config Upper pack)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {S : Distributions r} {A : Schwinger r}
    {B : Kernels r} {F : AnalyticData.Family r} {V : Windows (Index r)}
variable (b : Boundary S B) (e : E2 S) (h : WightmanAxioms B)

include b in
theorem state_total : Last.Total e.state := by
  obtain ⟨_,hm,hr⟩ := b
  exact e.state_total (hm.density (represented_holomorphic hr))

include b in
theorem comparison :
    ∃! U : e.Space ≃ₗᵢ[ℂ] h.reconstruct.Space, ∀ a, U (e.state a) = vector h a := by
  have ht := state_total b e
  have hg (a c : Word r) : ⟪e.state a,e.state c⟫_ℂ = ⟪vector h a,vector h c⟫_ℂ := by
    obtain ⟨_,hm,hr⟩ := b
    rw [gram h hr,e.point_inner (hm.density (represented_holomorphic hr))]
  obtain ⟨U,hU⟩ := Gram.unitary hg ht.test (total h).test
  refine ⟨U,hU,fun V hV => ?_⟩
  apply LinearIsometryEquiv.ext
  have he : V.toLinearIsometry.toContinuousLinearMap = U.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on ht
    rintro _ ⟨i,rfl⟩
    exact (hV i).trans (hU i).symm
  exact fun x => DFunLike.congr_fun he x

def unitary := (comparison b e h).exists.choose

theorem state (a : Word r) : unitary b e h (e.state a) = vector h a :=
  (comparison b e h).exists.choose_spec a

def packet (a : Packet r) := unitary b e h (e.vector a)

theorem packet_gram (a c : Packet r) : ⟪packet b e h a,packet b e h c⟫_ℂ = reflectedForm S a c := by
  simp only [packet,LinearIsometryEquiv.inner_map_map,e.gram]

theorem packet_total : Last.Total (packet b e h) := by
  apply Reeh.total_of_inner
  intro u hu
  obtain ⟨v,rfl⟩ := (unitary b e h).surjective u
  rw [map_eq_zero_iff _ (unitary b e h).injective]
  apply e.reflectionSpace.total.test
  intro a
  change ⟪e.vector a,v⟫_ℂ = 0
  rw [← (unitary b e h).inner_map_map,← inner_conj_symm]
  exact (congrArg conj (hu a)).trans (map_zero _)

theorem rational (s : Sample V) :
    unitary b e h (e.state (sampleWord s)) = h.osVector (configuration s) := by
  rw [state,vector,sample_insertions]

end Physical

end TensorOS
