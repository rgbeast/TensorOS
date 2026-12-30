module

public import TensorOS.CartesianPairing

@[expose] public section

/-!
# Reconstruction and the exact input test in an arbitrary real sector basis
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


namespace TensorOS.Cartesian

open MeasureTheory
variable {n m : ℕ}

namespace Family
variable {I : Type} (A : Family I)

open CompactOS
open ComponentData (Kernels Kinematics Clustering PointwiseLocal)

def reflected (X : Shell.Forms A.Label) : Shell.Forms A.Label :=
  fun n a => {
    toFun f := (A.parityOf a : ℂ) * conj (X n a (CompactOS.mirror n f))
    map_add' f g := by rw [map_add,map_add,map_add,mul_add]
    map_smul' c f := by
      simp only [map_smulₛₗ,smul_eq_mul,RingHom.id_apply,map_mul,starRingEnd_self_apply]
      ring }

def part (X : Shell.Forms A.Label) : Shell.Forms A.Label :=
  fun n a => (2:ℂ)⁻¹ • (X n a + A.reflected X n a)

theorem lift_reflected (X : Shell.Forms A.Label) :
    @Eq (Data A.rank) (A.lift (A.reflected X)) (dual (A.lift X)) := by
  funext n i
  apply LinearMap.ext
  intro f
  rw [dual_apply,lift_apply,lift_apply,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul,A.coeff_real,← mul_assoc,← A.coeff_sign]
  change A.coeff i u * (_ * _) = _
  ring

theorem lift_part (X : Shell.Forms A.Label) :
    @Eq (Data A.rank) (A.lift (A.part X)) (hermitianPart (A.lift X)) := by
  funext n i
  apply LinearMap.ext
  intro f
  have e := congrArg (fun Z : Data A.rank => Z i f) (A.lift_reflected X)
  rw [part_apply,← e,lift_apply,lift_apply,lift_apply,
    ← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [part,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  ring

variable {A} {X : Shell.Forms A.Label}

theorem Invariant.weak_iff (h : A.Invariant X) :
    Weak (A.lift X) ↔ MatrixPositive (A.hermitian X) ∧ Shell.Uniform X :=
  ⟨fun a => ⟨(real_iff h).mp a.positive,(A.growth_iff _).mp a.growth⟩,
    fun p => ⟨h.unit_lift,h.symmetries,lift_real h p.1,(A.growth_iff _).mpr p.2⟩⟩

theorem Invariant.axioms_iff (h : A.Invariant X) :
    Axioms (A.lift X) ↔ MatrixPositive (A.kernel X) ∧ Shell.Uniform X :=
  ⟨fun a => ⟨positive_iff.mp a.positive,(A.growth_iff _).mp a.growth⟩,
    fun p => ⟨h.unit_lift,h.symmetries,lift_positive p.1,(A.growth_iff _).mpr p.2⟩⟩

theorem Invariant.extension_iff (h : A.Invariant X) :
    MatrixPositive (A.kernel X) ∧ Shell.Uniform X ↔
    ∃! S : Distributions A.rank, @Eq (Data A.rank) (restrict S) (A.lift X) ∧
      Basic S ∧ OriginalGrowth S :=
  h.axioms_iff.symm.trans CompactOS.extension_iff

theorem Invariant.reconstruct (h : A.Invariant X) (p : MatrixPositive (A.kernel X))
    (g : Shell.Uniform X) :
    ∃! S : Distributions A.rank, @Eq (Data A.rank) (restrict S) (A.lift X) ∧
      A.back.apply (fun _ => restrict S) = X ∧ Basic S ∧ OriginalGrowth S ∧
      ∃! B : Kernels A.rank, FullBoundary S B ∧ Kinematics B ∧ OutputGrowth B ∧
        PointwiseLocal B ∧ (Cluster (A.lift X) ↔ Clustering B) := by
  obtain ⟨S,⟨e,t,u,b⟩,_⟩ := CompactOS.reconstruct (h.axioms_iff.mpr ⟨p,g⟩)
  refine ⟨S,⟨e,?_,t,u,b⟩,fun Z hz => restrict_injective (hz.1.trans e.symm)⟩
  rw [e,A.readback]

theorem Invariant.projected (h : A.Invariant X) (p : MatrixPositive (A.hermitian X))
    (g : Shell.Uniform X) :
    Axioms (A.lift (A.part X)) ∧ (A.part X = X ↔ MatrixPositive (A.kernel X)) := by
  have w := h.weak_iff.mpr ⟨p,g⟩
  refine ⟨A.lift_part X ▸ w.part,?_⟩
  constructor
  · intro e
    exact (h.axioms_iff.mp (w.fixed_iff.mp ((A.lift_part X).symm.trans
      (congrArg (fun Z => @lift I A Z) e)))).1
  exact fun m => A.lift_injective ((A.lift_part X).trans (w.fixed_iff.mpr (h.axioms_iff.mpr ⟨m,g⟩)))

end Family

end TensorOS.Cartesian
