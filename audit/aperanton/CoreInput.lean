module

public import Comparison

@[expose] public section

/-!
# Aperanton data as compact joint functionals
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

def convertTest (n : ℕ) : CoreTest n ≃ₗ[ℂ] OffDiagSchwartzSubmodule n where
  toFun f := ⟨f.val,(test_iff _).mpr f.property⟩
  invFun f := ⟨f.val,(test_iff _).mp f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def input (M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (σ : Index ρ → FullChannelIdx4D) : CompactOS.Data ρ :=
  fun {n} i => (M n (σ ∘ i)).comp (convertTest n).toLinearMap

lemma restrict_iff {X : Distributions ρ} :
    @Eq (CompactOS.Data ρ) (CompactOS.restrict X) (input M σ) ↔ Agrees M σ X := by
  constructor
  · intro h n i f
    exact congrArg (fun P : CompactOS.Data ρ => P i ((convertTest n).symm f)) h
  intro h
  funext n i
  exact LinearMap.ext fun f => h i (convertTest n f)

include A in
theorem input_growth (σ : Index ρ → FullChannelIdx4D) : Growth (input M σ) := by
  apply channel_growth (A.C_chan ∘ σ) (A.p_chan ∘ σ) (fun _ => A.hC_chan_ge_one _)
  intro n _ i δ hδ f hs
  rw [← Shell.inverse_power]
  exact A.hShell_growth n (σ ∘ i) hδ (convertTest n f) (fun x h => hs x h)

include A in
theorem input_unit (σ : Index ρ → FullChannelIdx4D) : UnitValue (input M σ) :=
  fun i f => A.hmc_os.2.1 (σ ∘ i) (convertTest 0 f)

include A in
theorem input_translation (σ : Index ρ → FullChannelIdx4D)
    (i : Fin n → Index ρ) (v : Spacetime4) (f g : CoreTest n)
    (e : ∀ x, g.val x = f.val (fun k => x k + v)) :
    input M σ i f = input M σ i g := by
  have he : convertTest n g = offDiagShiftN n (-v) (convertTest n f) := by
    apply Subtype.ext
    apply SchwartzMap.ext
    intro x
    refine (e x).trans (congrArg f.val ?_)
    change (fun k => x k + v) = x - (fun _ => -v)
    funext k
    rw [Pi.sub_apply,sub_neg_eq_add]
  change M n (σ ∘ i) (convertTest n f) = M n (σ ∘ i) (convertTest n g)
  rw [he,A.hmc_os.2.2.1]

include A in
theorem input_symmetry (σ : Index ρ → FullChannelIdx4D)
    (i : Fin n → Index ρ) (τ : Equiv.Perm (Fin n)) (f g : CoreTest n)
    (e : ∀ y, g.val y = f.val (y ∘ τ.symm)) :
    input M σ (i ∘ τ) g = input M σ i f := by
  have he : convertTest n g = offDiagPermN n τ.symm (convertTest n f) :=
    Subtype.ext (SchwartzMap.ext e)
  change M n ((σ ∘ i) ∘ τ) (convertTest n g) = M n (σ ∘ i) (convertTest n f)
  rw [he]
  exact A.hPerm_mix n (σ ∘ i) τ.symm (convertTest n f)

/-- One uniform Euclidean radius for a finite tuple of compact one-site tests. -/
theorem common_radius (s : Slab n) :
    ∃ R : ℝ, 0 < R ∧ ∀ i v, s.f i v ≠ 0 → euclidNormSq4 v ≤ R^2 := by
  have hc : IsCompact (⋃ i, tsupport ⇑(s.f i)) := isCompact_iUnion s.compact
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuous_euclidNormSq4.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro i v hv
  have h : euclidNormSq4 v ≤ C := le_trans (le_abs_self _)
    (hC v (mem_iUnion.mpr ⟨i,subset_tsupport ⇑(s.f i) hv⟩))
  nlinarith [le_abs_self C,abs_nonneg C]

def toChain (σ : Index ρ → FullChannelIdx4D) (a : CompactOS.Chain ρ) :
    MCPChain FullChannelIdx4D :=
  ⟨a.size,σ ∘ a.labels,a.slab.f, a.slab.window.low, a.slab.window.high,
    (common_radius a.slab).choose, (common_radius a.slab).choose_spec.1,a.slab.real,
    (common_radius a.slab).choose_spec.2,a.slab.inside,
    a.slab.window.positive,a.slab.window.nonempty,a.slab.window.separated⟩

lemma same_word (σ : Index ρ → FullChannelIdx4D) (a b : CompactOS.Chain ρ) :
    mcPairChan (toChain σ a) (toChain σ b) = σ ∘ joined a.labels b.labels := by
  change Fin.append (fun i => σ (a.labels (Fin.rev i))) (σ ∘ b.labels) =
    σ ∘ joined a.labels b.labels
  rw [joined,JointVacuum.join_order]
  funext j
  cases j using Fin.addCases <;> simp

#print axioms restrict_iff
#print axioms input_growth
#print axioms input_translation
#print axioms input_symmetry
#print axioms same_word

end AperantonAudit
