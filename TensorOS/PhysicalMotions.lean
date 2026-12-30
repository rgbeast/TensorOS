module

public import TensorOS.OSUnitary
public import TensorWightman.EuclideanGap

@[expose] public section

/-!
# Vacuum and Euclidean motions on the generating vectors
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
open MeasureTheory
variable {s : ℝ}

def empty (r : Tag → ℕ) : Word r :=
  ⟨0,Fin.elim0,0,fun i => i.elim0,fun i => i.elim0⟩

theorem packet_vacuum : packet b e h (emptyPacket r) = h.reconstruct.data.o.Ω := by
  have he : e.vector (emptyPacket r) = e.state (empty r) := by
    obtain ⟨_,hm,hr⟩ := b
    have ha := hm.density (represented_holomorphic hr)
    rw [e.integral_representation ha (a := emptyPacket r) (HasCompactSupport.of_compactSpace ⇑unitTest)]
    change (∫ x : Events 0, (1:ℂ) • e.point Fin.elim0 x) = _
    rw [Measure.volume_pi_eq_dirac (x := (0 : Events 0)),integral_dirac,one_smul,
      e.point_eq _ (show (0 : Events 0) ∈ positiveTimes 0 from (empty r).positive)]
    rfl
  unfold packet
  rw [he,state,vector,Word.insertions,empty,Multi.pack_zero,h.empty_vector]

theorem vacuum_mean (a : Packet r) :
    ⟪h.reconstruct.data.o.Ω,packet b e h a⟫_ℂ = mean S a := by
  rw [← packet_vacuum b e h,packet_gram,empty_left]

theorem heat (a : Word r) (hs : 0 ≤ s) :
    vector h (a.later s hs) = h.reconstruct.data.heat s (vector h a) := by
  have he : (a.later s hs).insertions = Multi.translate (s,0) a.insertions := by
    rw [Multi.translate,Word.insertions,Word.insertions,Multi.change_pack]
    change pack (basis ∘ a.labels) (Forward.asFour _ (a.config + fun _ => time s)) = _
    rw [map_add]
    rfl
  rw [vector,he,h.os_time a.upper hs,vector]

theorem spatial (a : Word r) (d : Space3) :
    vector h (a.across d) = h.reconstruct.data.spectral.A.T (0,d) (vector h a) := by
  have he : (a.across d).insertions = Multi.translate (0,d) a.insertions := by
    rw [Multi.translate,Word.insertions,Word.insertions,Multi.change_pack]
    change pack (basis ∘ a.labels) (Forward.asFour _ (a.config + fun _ => step d)) = _
    rw [map_add]
    rfl
  rw [vector,he]
  exact h.fields.os_space (TensorExample.translations h.words) a.upper d

end Physical

end TensorOS
