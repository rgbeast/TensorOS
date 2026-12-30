module

public import TensorOS.Cube

@[expose] public section

/-!
# Simultaneous continuation for an explicit shrinking family

For fixed real spatial centers the same exponent works at every
width. The varying constant is polynomial in the radius bound and
the inverse width at fixed arity.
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
open Gaps
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {L : Set (Index r)} {S : Distributions r} {s : ℕ} {α β γ : ℝ}

namespace Probe

def size (R w : ℝ) : ℝ := 1 + Real.exp 2 ^ 4 + 64*w⁻¹ + R + w

def atoms (i : Fin n → Index r) (u : Events n) (hu : ∀ j, u j 0 = 0)
    {w δ : ℝ} (hw : 0 < w) (hd : w < δ) (j : Fin n) : Atom r δ :=
  atom (i j) (u j) hw (by simpa [hu j] using hd)

lemma localized {R w δ : ℝ} (hR : 0 ≤ R) (i : Fin n → Index r) (hi : ∀ j, i j ∈ L)
    (u : Events n) (hu : ∀ j, u j 0 = 0) (hb : ∀ j, ‖u j‖ ≤ R)
    (hw : 0 < w) (hd : w < δ) (j : Fin n) :
    atoms i u hu hw hd j ∈ Atom.probes L δ (size R w) 3 := by
  have ha : 0 ≤ Real.exp 2 ^ 4 := by positivity
  have ht := inv_pos.mpr hw
  refine atom_mem (hi j) (u j) hw _ ?_ ?_ ?_ <;> unfold size <;> linarith [hb j]

end Probe

theorem LinearGrowth.localized_times (h : LinearGrowth S L s α β γ)
    (et : E1a S) (e : E2 S) (i : Fin (n+1) → Index r) (hi : ∀ j, i j ∈ L)
    (u : Events (n+1)) (hu : ∀ j, u j 0 = 0) {R w δ : ℝ} (hR : 0 ≤ R) (hb : ∀ j, ‖u j‖ ≤ R)
    (hw : 0 < w) (hd : w < δ) (hδ : δ ≤ 1) :
    let a := Probe.atoms i u hu hw hd
    let g := Atom.scheduled S (Gaps.all n) a
    let C := Real.log (Atom.base α β (Probe.size R w) s 3)
    let b := Atom.exponent γ s 3
    Newton.JointBranch g (Newton.joint g)
      (Balance.constant C b (n+1) n * 6^Balance.degree b (n+1) n) (Balance.degree b (n+1) n) := by
  have hr : 1 ≤ Probe.size R w := by
    unfold Probe.size
    linarith [show 0 ≤ Real.exp 2 ^ 4 by positivity,inv_pos.mpr hw]
  simpa only [Fintype.card_fin] using! h.joint_times et e hr (hw.trans hd) (hδ.trans hr)
    (Nat.succ_pos _) (Gaps.all n) _ (Probe.localized hR i hi u hu hb hw hd)

end TensorOS
