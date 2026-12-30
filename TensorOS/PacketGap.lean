module

public import TensorOS.PhysicalPackets

@[expose] public section

/-!
# A fixed-step energy gap test on the original Euclidean distributions

The inequality is a positive-semidefinite matrix inequality on arbitrary
finite families of smeared words, with the vacuum subtracted.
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
open Fields (basis)
open ComponentData (Kernels WightmanAxioms)
open EuclideanStates (Sample Windows configuration)
open Multi (Config Upper pack)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ} {S : Distributions r} {A : Schwinger r}
    {B : Kernels r} {F : AnalyticData.Family r} {V : Windows (Index r)}
open Reconstruction (MatrixPositive)
open JointVacuum (Model)
variable {s : ℝ}

def connected (S : Distributions r) (s : ℝ) (a c : Packet r) :=
  gap S a c s - conj (mean S a) * mean S c

def stepMatrix (S : Distributions r) (s μ : ℝ) (a c : Packet r) :=
  (Real.exp (-(s*μ)) : ℂ) * connected S 0 a c - connected S s a c

def PacketBound (S : Distributions r) (s μ : ℝ) := MatrixPositive (stepMatrix S s μ)

namespace Physical
variable (b : Boundary S B) (e : E2 S) (h : WightmanAxioms B) (et : E1a S)
include et

theorem centered (hs : 0 ≤ s) (a c : Packet r) :
    let d := h.reconstruct.data
    ⟪d.o.Q (packet b e h a),d.heat s (d.o.Q (packet b e h c))⟫_ℂ = connected S s a c := by
  dsimp only
  rw [h.reconstruct.data.heat_centered,← packet_heat b e h et _ hs,
    packet_gram,vacuum_mean,vacuum_mean,connected,gap_eq S a c hs]

theorem difference (hs : 0 ≤ s) (μ : ℝ) (a c : Packet r) :
    let d := h.reconstruct.data
    ⟪d.o.Q (packet b e h a),d.difference s μ (packet b e h c)⟫_ℂ =
      stepMatrix S s μ a c := by
  have he := centered b e h et (s := 0) le_rfl a c
  dsimp only at he ⊢
  rw [h.reconstruct.data.heat_identity] at he
  rw [h.reconstruct.data.difference_apply,he,centered b e h et hs,stepMatrix]

include b e in
theorem gap_iff (hs : 0 < s) (μ : ℝ) :
    h.reconstruct.data.J.projection {p | p 3 ∈ Ioo 0 μ} = 0 ↔ PacketBound S s μ := by
  rw [h.reconstruct.data.heat_matrix_iff (packet_total b e h) hs]
  exact iff_of_eq (congrArg MatrixPositive
    (funext fun a => funext fun c => difference b e h et hs.le μ a c))

include b e h in
theorem model_gap_iff {M : Model (TensorLabels.Space r)}
    (hm : ComponentData.Represents B M) (hs : 0 < s) (μ : ℝ) :
    M.data.J.projection {p | p 3 ∈ Ioo 0 μ} = 0 ↔ PacketBound S s μ :=
  (h.transfer hm μ).trans (gap_iff b e h et hs μ)

end Physical

end TensorOS
