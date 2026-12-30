module

public import SlabComparison

@[expose] public section

/-!
# Rotation of mixed ordinary tensor words

Recover the real action on basis channels from the complex action
and its Wick intertwiner. Both the quadrant of the Wick rotation and
the order of the two matrix indices enter this calculation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecSmearedField4D Aperanton.LatticeGaugeModel4D
open Aperanton.OSGlobalPoincareGroupLaw4D Aperanton.OSRealTime
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS TensorOS.CompactOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Indices reindex Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}
  {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

open Aperanton.LorentzForwardTube4D Matrix
open TensorWightman.QFT.Scalar.TimeFirst (Mat)

abbrev Rot := Matrix.specialOrthogonalGroup (Fin 4) ℝ

def four : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv f := by funext k; fin_cases k <;> rfl
  right_inv _ := rfl

abbrev sector : Sector → A.SectorIdx
  | .scalar => A.secScalar
  | .stress => A.secStress
  | .curvature => A.secCurv

def slots : (s : Sector) → (Fin (rank s) → Fin 4) ≃ Fin (A.secDim (sector A s))
  | .scalar =>
    { toFun := fun _ => A.idxScalar
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun i => (A.hSecScalar_dim i).symm }
  | .stress => (finTwoArrowEquiv (Fin 4)).trans A.equivStress
  | .curvature => four.trans A.equivCurv

def location (i : Index rank) : Σ s, Fin (A.secDim s) :=
  ⟨sector A i.1,slots A i.1 i.2⟩

lemma basis_eq (i : Index rank) : A.basisChan (location A i) = channel i := by
  obtain ⟨s,u⟩ := i
  cases s with
  | scalar => exact A.hBasis_scalar
  | stress => exact A.hBasis_stress (u 0,u 1)
  | curvature => exact A.hBasis_curv (u 0,u 1,u 2,u 3)

lemma phase_power (s : Sector) (u : Fin (rank s) → Fin 4) :
    fullWickPhase4D (canonicalWickPhaseInr θ) (channel ⟨s,u⟩) =
      ∏ k, indexWickFactor (u k) := by
  cases s with
  | scalar => simp [channel,rank,tagWickPhase]
  | stress =>
    change _ = ∏ k : Fin 2, indexWickFactor (u k)
    rw [Fin.prod_univ_two]
    rfl
  | curvature =>
    change _ = ∏ k : Fin 4, indexWickFactor (u k)
    rw [Fin.prod_univ_four]
    rfl

lemma complex_power (s : Sector) (u v : Fin (rank s) → Fin 4) (g : ComplexSO4) :
    A.M_cso4 (sector A s) g (slots A s u) (slots A s v) =
      ∏ k, wickConjMat g (u k) (v k) := by
  cases s with
  | scalar =>
    change _ = ∏ k : Fin 0, wickConjMat g (u k) (v k)
    rw [Finset.prod_of_isEmpty]
    exact A.hM_scalar g
  | stress =>
    change _ = ∏ k : Fin 2, wickConjMat g (u k) (v k)
    rw [Fin.prod_univ_two]
    exact A.hM_stress g (u 0,u 1) (v 0,v 1)
  | curvature =>
    change _ = ∏ k : Fin 4, wickConjMat g (u k) (v k)
    rw [Fin.prod_univ_four]
    exact A.hM_curv g (four u) (four v)

lemma real_power (s : Sector) (u v : Fin (rank s) → Fin 4) (R : Rot) :
    (A.D_so4 (sector A s) R (slots A s u) (slots A s v) : ℂ) =
      ∏ k, (R.1 (u k) (v k) : ℂ) := by
  have he := A.hM_embedSO4 (sector A s) R (slots A s u) (slots A s v)
  have hb (f : Fin (rank s) → Fin 4) :
      A.basisChan ⟨sector A s,slots A s f⟩ = channel ⟨s,f⟩ := basis_eq A ⟨s,f⟩
  rw [hb,hb,complex_power,phase_power,phase_power] at he
  have hn : (∏ k, indexWickFactor (v k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    unfold indexWickFactor
    split <;> simp
  apply mul_left_cancel₀ hn
  rw [← he,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => wickConjMat_embedSO4Real_mul_wickFactor R _ _

def positions (i : Fin n → Index rank) : Indices i ≃
    ((k : Fin n) → Fin (A.secDim (location A (i k)).1)) :=
  Equiv.piCongrRight fun k => slots A (i k).1

include A in
theorem input_rotation (i : Fin n → Index rank) (U : Mat) (hu : Rotation U)
    (f g : CoreTest n) (hg : ∀ x, g.val x = f.val (fun k => U *ᵥ x k)) :
    (∑ b : Indices i, tensorEntry (liftMat U) i b * input M channel (reindex i b) f) =
      input M channel i g := by
  let R : Rot := ⟨U,(Matrix.mem_orthogonalGroup_iff' _ _).mpr hu.1,hu.2⟩
  let a := fun k => location A (i k)
  have ha : (fun k => A.basisChan (a k)) = channel ∘ i := funext fun k => basis_eq A (i k)
  have he := A.hSchwinger_so4_basis n a R (convertTest n f)
  have hf : offDiagO4N n ⟨R.1,R.2.1⟩ (convertTest n f) = convertTest n g :=
    Subtype.ext (SchwartzMap.ext fun x => (hg x).symm)
  rw [ha,hf] at he
  refine Eq.trans ?_ he.symm
  rw [← Equiv.sum_comp (positions A i)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlabel : (fun k => A.basisChan ⟨(a k).1,positions A i b k⟩) =
      channel ∘ reindex i b := funext fun k => basis_eq A ((reindex i b) k)
  rw [hlabel,Complex.ofReal_prod]
  apply congrArg (· * M n (channel ∘ reindex i b) (convertTest n f))
  exact Finset.prod_congr rfl fun k _ => (real_power A (i k).1 (b k) (i k).2 R).symm

include A in
theorem input_symmetries : Symmetries (input M channel) :=
  ⟨input_translation A channel,input_rotation A,input_symmetry A channel⟩

#print axioms basis_eq
#print axioms complex_power
#print axioms real_power
#print axioms input_rotation
#print axioms input_symmetries

end AperantonAudit
