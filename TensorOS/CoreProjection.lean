module

public import TensorOS.AdjointGram

@[expose] public section

/-!
# A canonical projection for data satisfying real-part positivity
-/

noncomputable section
open Set Function Filter Topology Matrix
open scoped Real ComplexConjugate ContDiff
open TensorWightman TensorWightman.QFT
open TensorWightman.Profile TensorWightman.Tube
open TensorWightman.QFT.Reconstruction (Frame MatrixPositive)
open TensorWightman.QFT.Scalar.TimeFirst
open TensorWightman.QFT.Fields (Index unitVec)
open TensorWightman.QFT.ComponentData (Indices reindex)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)


namespace TensorOS.CompactOS

open MeasureTheory Separated
variable {Tag : Type} {r : Tag → ℕ} {n m : ℕ} {P Q : Data r}

structure Weak (P : Data r) : Prop where
  unit : UnitValue P
  invariance : Symmetries P
  positive : RealPositive P
  growth : Growth P

theorem Axioms.weak (h : Axioms P) : Weak P :=
  ⟨h.unit,h.invariance,Positive.real_part h.positive,h.growth⟩

lemma UnitValue.part (h : UnitValue P) : UnitValue (hermitianPart P) := by
  intro i f
  rw [part_apply,h,h.dual_data]
  ring

lemma Symmetries.part (h : Symmetries P) : Symmetries (hermitianPart P) := by
  constructor
  · intro n i v f g he
    rw [part_apply,part_apply,h.translation i v f g he,h.dual_data.translation i v f g he]
  · intro n i U hu f g he
    simp only [part_apply,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib,
      h.rotation i U hu f g he,h.dual_data.rotation i U hu f g he]
  intro n i σ f g he
  rw [part_apply,part_apply,h.symmetry i σ f g he,h.dual_data.symmetry i σ f g he]

theorem part_bound (i : Fin n → Index r) (f : CoreTest n) :
    ‖hermitianPart P i f‖ ≤ (‖P i f‖ + ‖P i (mirror n f)‖)/2 := by
  rw [part_apply,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le ..).trans ?_) (by norm_num)
  rw [dual_apply,norm_mul,parity_norm,one_mul,Complex.norm_conj]

lemma Growth.part (h : Growth P) : Growth (hermitianPart P) := by
  intro T ht
  obtain ⟨D,q,b,hD,hg⟩ := h T ht
  refine ⟨D,q,b,hD,?_⟩
  intro n hn i hi δ R hd hu hr f hs
  have hp := hg hn i hi hd hu hr (mirror n f) (mirror_shell hs)
  rw [mirror_integral] at hp
  exact (part_bound i f).trans (by linarith [hg hn i hi hd hu hr f hs])

theorem Weak.part (h : Weak P) : Axioms (hermitianPart P) :=
  ⟨h.unit.part,h.invariance.part,(positive_part_iff h.invariance).mpr h.positive,h.growth.part⟩

theorem Axioms.self_dual (h : Axioms P) : @Eq (Data r) (dual P) P := by
  obtain ⟨X,⟨e,u,_⟩,_⟩ := extension_iff.mp h
  rw [← e]
  funext n i
  apply LinearMap.ext
  intro f
  have t := E2.reality u.positive u.normalized u.invariance u.symmetry i
    (includeTest n f) (includeTest n (mirror n f)) (mirror_apply f)
  have w := congrArg (conj : ℂ → ℂ) t
  rw [starRingEnd_self_apply,map_mul,parity_conj] at w
  exact w.symm

lemma part_eq_of_self_dual (d : @Eq (Data r) (dual P) P) :
    @Eq (Data r) (hermitianPart P) P := by
  funext n i
  apply LinearMap.ext
  intro f
  have e : dual P i f = P i f := congrArg (fun F : Data r => F i f) d
  rw [part_apply,e]
  ring

theorem part_part (P : Data r) :
    @Eq (Data r) (hermitianPart (hermitianPart P)) (hermitianPart P) :=
  part_eq_of_self_dual (dual_part P)

theorem Weak.fixed_iff (h : Weak P) :
    @Eq (Data r) (hermitianPart P) P ↔ Axioms P :=
  ⟨fun e => e ▸ h.part,fun a => part_eq_of_self_dual a.self_dual⟩

end TensorOS.CompactOS
