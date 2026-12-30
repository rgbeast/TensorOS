module

public import TensorOS.RotateTests

@[expose] public section

/-!
# Returning a sector limit to the original frame by tensor covariance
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
open MeasureTheory Separated ComponentData
open Fields (Args basis)
open JointVacuum (chamber)
namespace Reverse
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {B : Kernels r} {F : AnalyticData.Family r} {x : Events n}
variable (h : SectorData r)
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

theorem rotated_limit (i : Fin n → Index r) (j : Fin m → Index r)
    {t : ℕ → Point} {U : Mat} (hu : Rotation U)
    (hc : ∀ k, ‖U *ᵥ t k‖ ≤ 2*(U *ᵥ t k) 0)
    (hs : Tendsto (fun k => (U *ᵥ t k) 0) atTop atTop)
    (hd : escapes (fun k => spacePart (U *ᵥ t k)))
    {f : ZeroTest n} {g : ZeroTest m} {a : ℕ → ZeroTest (n+m)}
    (ha : ∀ k, Compatible f g (t k) (a k)) :
    Tendsto (fun k => h.S (Fin.append i j) (a k)) atTop
      (𝓝 (h.S i f * h.S j g)) := by
  let l := Fin.append i j
  let e := h.invariance
  have hh := product_rotation e hu (Fin.append i j) (rotate_apply hu f) (rotate_apply hu g)
  rw [(appended i j).1,(appended i j).2] at hh
  rw [← hh]
  have hv (b : Indices l) :
      Tendsto (fun k => h.S (reindex l b) (rotateTest hu (a k))) atTop
        (𝓝 (h.S (reindex l b ∘ Fin.castAdd m) (rotateTest hu f) *
          h.S (reindex l b ∘ Fin.natAdd n) (rotateTest hu g))) := by
    have ht := sector_limit h (reindex l b ∘ Fin.castAdd m) (reindex l b ∘ Fin.natAdd n)
      hc hs hd (fun k => (ha k).rotate hu)
    rw [show Fin.append (reindex l b ∘ Fin.castAdd m) (reindex l b ∘ Fin.natAdd n) =
      reindex l b from Fin.append_castAdd_natAdd] at ht
    exact ht
  apply (tendsto_finsetSum _ (fun b _ => (hv b).const_mul (tensorEntry (liftMat U) l b))).congr'
  filter_upwards with k
  exact e.rotation l U hu _ _ (rotate_apply hu (a k))

end Reverse

end TensorOS
