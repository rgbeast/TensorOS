module

public import TensorOS.SectorBound

@[expose] public section

/-!
# Null time coincidences and product volume in block coordinates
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
open JointVacuum (join_order)
variable {m : ℕ} {y : Events m} {δ : ℝ}

lemma apart_ae (n : ℕ) : ∀ᵐ x : Events n, apartTimes x := by
  have h (i j : Fin n) : ∀ᵐ x : Events n, x i 0 = x j 0 → i = j := by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ => hij
    let s : Submodule ℝ (Events n) := {
      carrier := {v | v i 0 = v j 0}
      zero_mem' := rfl
      add_mem' := fun ha hb => congrArg₂ (· + ·) ha hb
      smul_mem' := fun a _ h => congrArg (a * ·) h }
    have hs : s ≠ ⊤ := by
      intro he
      let v : Events n := fun k => if k = i then time 1 else 0
      have hv : v ∈ s := he.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ (Events n)))
      change v i 0 = v j 0 at hv
      simp [v,Ne.symm hij] at hv
    rw [ae_iff]
    simp only [not_imp,hij,not_false_eq_true,and_true]
    exact Measure.addHaar_submodule volume s hs
  have ha : ∀ᵐ x : Events n, ∀ i j, x i 0 = x j 0 → i = j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  exact ha.mono fun _ hx _ _ => hx _ _

def leftBlock (n m : ℕ) (x : Events (n+m)) : Events n := x ∘ Fin.castAdd m

def rightBlock (n m : ℕ) (x : Events (n+m)) : Events m := x ∘ Fin.natAdd n

lemma both_apart (n m : ℕ) :
    ∀ᵐ x : Events (n+m), apartTimes (leftBlock n m x) ∧ apartTimes (rightBlock n m x) := by
  filter_upwards [apart_ae (n+m)] with x hx
  exact ⟨fun _ _ h => Fin.castAdd_injective _ _ (hx h),fun i j h =>
    by simpa using (show i.natAdd n = j.natAdd n from hx h)⟩

def blocks (n m : ℕ) : Events n × Events m ≃ᵐ Events (n+m) where
  toFun z := Fin.append z.1 z.2
  invFun z := (leftBlock n m z,rightBlock n m z)
  left_inv := fun z => Prod.ext (funext fun _ => Fin.append_left _ _ _)
    (funext fun _ => Fin.append_right _ _ _)
  right_inv := fun _ => Fin.append_castAdd_natAdd
  measurable_toFun := by
    change Measurable (fun z : Events n × Events m => Fin.append z.1 z.2)
    apply measurable_pi_iff.mpr
    intro i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> fun_prop
  measurable_invFun := by
    change Measurable (fun z : Events (n+m) => (leftBlock n m z,rightBlock n m z))
    unfold leftBlock rightBlock
    simp only [Function.comp_def]
    fun_prop

theorem blocks_volume (n m : ℕ) : MeasurePreserving (blocks n m) := by
  have hm := (blocks n m).measurable
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (blocks n m) ⁻¹' Set.pi univ s = Set.pi univ (s ∘ Fin.castAdd m) ×ˢ
      Set.pi univ (s ∘ Fin.natAdd n) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod,Function.comp_apply]
    change (∀ k, Fin.append z.1 z.2 k ∈ s k) ↔ _
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (i.castAdd m),fun j => by simpa using h (j.natAdd n)⟩
    · rintro ⟨a,b⟩ k
      cases k using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> first | apply a | apply b
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he]
  change ((volume : Measure (Events n)).prod (volume : Measure (Events m))) (_ ×ˢ _) = _
  rw [Measure.prod_prod, volume_pi_pi, volume_pi_pi, Fin.prod_univ_add]
  rfl

end Reverse

end TensorOS
