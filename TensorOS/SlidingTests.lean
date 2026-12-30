module

public import TensorOS.BlockVolume

@[expose] public section

/-!
# Joint flat tests for a translated product and a fixed integrable majorant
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
variable {f : ZeroTest n} {g : ZeroTest m}

def offset (n m : ℕ) (t : Point) : Events (n+m) :=
  Fin.append (0 : Events n) (fun _ : Fin m => t)

lemma assemble (w : Events (n+m)) : Fin.append (leftBlock n m w) (rightBlock n m w) = w :=
  Fin.append_castAdd_natAdd

lemma slide_eq (w : Events (n+m)) (t : Point) :
    slide (leftBlock n m w) (rightBlock n m w) t = w + offset n m t := by
  funext k
  cases k using Fin.addCases <;> simp [slide,leftBlock,rightBlock,offset]

def Compatible (f : ZeroTest n) (g : ZeroTest m) (t : Point) (a : ZeroTest (n+m)) :=
  ∀ w, a.val (w + offset n m t) = f.val (leftBlock n m w) * g.val (rightBlock n m w)

lemma compatible_of_product {t : Point} (g' : ZeroTest m)
    (hg : ∀ y, g'.val y = g.val (fun k => y k - t)) (a : ZeroTest (n+m))
    (ha : ∀ w, a.val w = f.val (w ∘ Fin.castAdd m) * g'.val (w ∘ Fin.natAdd n)) :
    Compatible f g t a := by
  intro w
  rw [ha,hg]
  simp [Function.comp_def,offset,leftBlock,rightBlock]

def integrand (i : Fin n → Index r) (j : Fin m → Index r)
    (a : ZeroTest (n+m)) (t : Point) (w : Events (n+m)) :=
  h.point (Fin.append i j) (w + offset n m t) * a.val (w + offset n m t)

theorem dominated (i : Fin n → Index r) (j : Fin m → Index r)
    {t : ℕ → Point} (hc : ∀ k, ‖t k‖ ≤ 2*t k 0)
    {a : ℕ → ZeroTest (n+m)} (ha : ∀ k, Compatible f g (t k) (a k)) :
    ∃ b : Events (n+m) → ℝ, Integrable b ∧ ∀ k, ∀ᵐ w,
      ‖integrand h i j (a k) (t k) w‖ ≤ b w := by
  obtain ⟨C,N,hC,he⟩ := sector_bound h i j
  obtain ⟨l,hl⟩ := integrable_weight (n+m)
  let p := JointVacuum.translateTest (-offset n m (t 0)) (a 0).val
  have hp (k : ℕ) (w : Events (n+m)) : p w = (a k).val (w + offset n m (t k)) := by
    unfold p
    rw [JointVacuum.translateTest_apply,sub_neg_eq_add,ha 0,ha k]
  refine ⟨_,hl.mul_const (C * cost N l p),fun k => ?_⟩
  filter_upwards [both_apart n m] with w hw
  rw [integrand,← hp k]
  apply translated_majorant hC l p (a k) (hp k)
  intro δ hz
  have hu := he (leftBlock n m w) (rightBlock n m w) (t k) δ hw.1 hw.2 (hc k)
  rw [slide_eq,assemble] at hu
  exact hu hz

end Reverse

end TensorOS
