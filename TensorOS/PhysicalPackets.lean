module

public import TensorOS.PhysicalMotions

@[expose] public section

/-!
# Time and spatial translations for arbitrary joint Schwartz packets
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
variable {s : ℝ}

theorem packet_limit {a : Word r} (p : a.Approximation) :
    Tendsto (fun k => packet b e h (p.packet k)) atTop (𝓝 (vector h a)) := by
  rw [← state b e h a]
  have ha : ∃ A, OrderedDensity S A := by
    obtain ⟨_,hm,hr⟩ := b
    exact ⟨_,hm.density (represented_holomorphic hr)⟩
  obtain ⟨A,ha⟩ := ha
  exact ((unitary b e h).continuous.tendsto _).comp (e.state_limit ha p)

lemma exchange (et : E1a S) (a c : Packet r) (hs : 0 ≤ s) :
    ⟪packet b e h (a.later s hs),packet b e h c⟫_ℂ =
      ⟪packet b e h a,packet b e h (c.later s hs)⟫_ℂ := by
  rw [packet_gram,packet_gram]
  have he := a.combine_time c et s 0 hs le_rfl
  simpa only [Packet.later_zero,add_zero] using he

theorem packet_heat (et : E1a S) (a : Packet r) (hs : 0 ≤ s) :
    packet b e h (a.later s hs) = h.reconstruct.data.heat s (packet b e h a) := by
  apply sub_eq_zero.mp
  apply (total h).test
  intro c
  rw [inner_sub_right,← h.reconstruct.data.heat_symmetric,← heat h c hs,sub_eq_zero]
  have h₀ := packet_limit b e h c.approximation
  have h₁ : Tendsto (fun k => packet b e h ((c.approximation.packet k).later s hs)) atTop
      (𝓝 (vector h (c.later s hs))) :=
    packet_limit b e h (c.approximation.shift (time s) (by rwa [time_time]))
  refine tendsto_nhds_unique (h₀.inner tendsto_const_nhds) ?_
  exact (h₁.inner (tendsto_const_nhds (x := packet b e h a))).congr fun _ =>
    exchange b e h et _ a hs

theorem spatial_intertwines (et : E1a S) (d : Space3) (v : e.Space) :
    unitary b e h (e.spatial et d v) =
      h.reconstruct.data.spectral.A.T (0,d) (unitary b e h v) := by
  let U := (unitary b e h).toLinearIsometry.toContinuousLinearMap
  let X := (e.spatial et d).toLinearIsometry.toContinuousLinearMap
  have he : U.comp X = (h.reconstruct.data.spectral.A.T (0,d)).comp U := by
    apply ContinuousLinearMap.ext_on (state_total b e)
    rintro _ ⟨a,rfl⟩
    change unitary b e h (e.spatial et d (e.state a)) =
      h.reconstruct.data.spectral.A.T (0,d) (unitary b e h (e.state a))
    have ha := Matches.density b.choose_spec.1 (represented_holomorphic b.choose_spec.2)
    rw [e.spatial_state et ha,state b e h,state b e h,spatial]
  exact DFunLike.congr_fun he v

theorem packet_spatial (et : E1a S) (a : Packet r) (d : Space3) :
    packet b e h (a.across d) =
      h.reconstruct.data.spectral.A.T (0,d) (packet b e h a) := by
  unfold packet
  rw [← e.spatial_vector et a d,spatial_intertwines]

end Physical

end TensorOS
