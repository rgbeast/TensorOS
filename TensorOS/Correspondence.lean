module

public import TensorOS.TraceRigidity
public import TensorOS.OriginalGrowth

@[expose] public section

/-!
# The two tensor Osterwalder–Schrader implications and their common range

In the reverse direction ordinary temperedness suffices. In the forward
direction OS II growth is sufficient for existence. Exact inversion is
stated on the reconstructible range without assuming a converse estimate.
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
open ComponentData (Kernels WightmanAxioms)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {B : Kernels r}

theorem Reverse.euclidean (h : WightmanAxioms B) : Euclidean (Reverse.construct h) where
  normalized := Reverse.normalized h
  invariance := Reverse.invariance h
  positive := Reverse.positive h
  cluster := Reverse.cluster h
  symmetry := Reverse.symmetry h

/-- The reverse OS theorem on the entire zero-diagonal space. -/
theorem tensor_os_reverse (h : WightmanAxioms B) :
    ∃! S : Distributions r, FullBoundary S B ∧ Euclidean S ∧ Reality S :=
  ⟨Reverse.construct h,⟨Reverse.full h,Reverse.euclidean h,Reverse.reality h⟩,
    fun _ a => a.1.left_unique (Reverse.full h)⟩

theorem FullBoundary.axioms (a : FullBoundary S B) (h : WightmanAxioms B) :
    Euclidean S ∧ Reality S := by
  rw [a.left_unique (Reverse.full h)]
  exact ⟨Reverse.euclidean h,Reverse.reality h⟩

theorem FullBoundary.extendsWord (a : FullBoundary S B) : Extends S := by
  obtain ⟨F,h,hr⟩ := a
  exact extends_iff.mpr ⟨F,h.ordered,hr.regular⟩

theorem correspondence : (Euclidean S ∧ Extends S) ↔
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B := by
  constructor
  · rintro ⟨e,g⟩
    obtain ⟨B,⟨hb,hw⟩,_⟩ := e.reconstruct g
    exact ⟨B,⟨hb.full e.invariance e.symmetry,hw⟩,fun _ h => h.1.ordered.unique hb⟩
  · rintro ⟨B,⟨hb,hw⟩,_⟩
    exact ⟨(hb.axioms hw).1,hb.extendsWord⟩

abbrev EuclideanRange (r : Tag → ℕ) :=
  {S : Distributions r // Euclidean S ∧ Extends S}

abbrev WightmanRange (r : Tag → ℕ) :=
  {B : Kernels r // WightmanAxioms B}

/-- Neither range contains a choice of analytic functions. -/
def wickEquiv (r : Tag → ℕ) : WightmanRange r ≃ EuclideanRange r where
  toFun w := ⟨Reverse.construct w.property,Reverse.euclidean w.property,
    (Reverse.full w.property).extendsWord⟩
  invFun s := ⟨(correspondence.mp s.property).exists.choose,
    (correspondence.mp s.property).exists.choose_spec.2⟩
  left_inv w := by
    apply Subtype.ext
    exact (correspondence.mp
      (show Euclidean (Reverse.construct w.property) ∧ Extends (Reverse.construct w.property)
        from ⟨Reverse.euclidean w.property,(Reverse.full w.property).extendsWord⟩)).exists.choose_spec.1.unique
          (Reverse.full w.property)
  right_inv s := by
    apply Subtype.ext
    exact (Reverse.full (correspondence.mp s.property).exists.choose_spec.2).left_unique
      (correspondence.mp s.property).exists.choose_spec.1

theorem wickEquiv_iff (w : WightmanRange r) (s : EuclideanRange r) :
    wickEquiv r w = s ↔ FullBoundary s.val w.val := by
  constructor
  · rintro rfl
    exact Reverse.full w.property
  · intro h
    exact Subtype.ext ((Reverse.full w.property).left_unique h)

theorem Euclidean.in_range (e : Euclidean S) (g : OriginalGrowth S) :
    ∃ w : WightmanRange r, @(wickEquiv r w).val = @S ∧ OutputGrowth w.val := by
  obtain ⟨B,⟨h,hw,hg⟩,_⟩ := tensor_os_original e g
  exact ⟨⟨B,hw⟩,(Reverse.full hw).left_unique h,hg⟩

end TensorOS
