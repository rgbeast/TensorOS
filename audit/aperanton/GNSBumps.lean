module

public import GNSZero

@[expose] public section

/-!
# Aperanton product bumps eventually form admissible real slabs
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

open TensorOS.Cartesian
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open TensorWightman.QFT.JointVacuum (JointTest cross join_order)
open TensorWightman.QFT.Scalar.TimeFirst (conjTensorProduct pull)
open TensorWightman.QFT.ComponentData (TestPacket mixed WightmanAxioms)
open TensorOS.Separated
namespace AllSectors.GNS
variable {X : Distributions (rank A)} {B : Kernels (rank A)}
  (e : @Eq (CompactOS.Data (rank A)) (CompactOS.restrict X) (arrays A))

open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTimeGap
open Aperanton.L1Translates (trS)
open TensorWightman.QFT.Wightman.Multiplet (multiplier)

open Metric

def probeAt (x : Events n) (k : ℕ) := trS x (prodBump ((1/2:ℝ)^k) (pow_half_pos k) n)

def site (x : Spacetime4) (k : ℕ) : Site :=
  SchwartzMap.compSubConstCLM ℂ x (nbump _ (pow_half_pos k))

lemma site_support (x : Spacetime4) (k : ℕ) :
    tsupport ⇑(site x k) ⊆ closedBall x ((1/2:ℝ)^k) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (pow_half_pos k).le).mpr
  exact fun μ => (abs_coord_lt_of_nbump_ne_zero (pow_half_pos k) (v := z - x) hz μ).le

lemma site_compact (x : Spacetime4) (k : ℕ) : HasCompactSupport ⇑(site x k) :=
  (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) (site_support x k)

lemma test_eq (x : Events n) (k : ℕ) :
    CompactOS.product (fun i => site (x i) k) = probeAt x k := by
  apply SchwartzMap.ext
  intro y
  rw [CompactOS.product_apply]
  rfl

lemma small : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma probe_limit (x : Events n) : Concentrates atTop (probeAt x) x := by
  constructor
  · intro k
    refine ⟨?_,(integral_sub_right_eq_self _ x).trans (integral_prodBump _ (pow_half_pos k) _),
      (integral_sub_right_eq_self (fun u => ‖prodBump _ (pow_half_pos k) n u‖) x).trans
        (integral_norm_prodBump _ (pow_half_pos k) _)⟩
    rw [← test_eq]
    exact product_compact _ (fun i => site_compact _ _)
  intro V hv
  obtain ⟨δ,hδ,h⟩ := nhds_basis_closedBall.mem_iff.mp hv
  filter_upwards [small.eventually (ge_mem_nhds hδ)] with k hk
  rw [← test_eq]
  intro z hz
  apply h
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro i
  have hi := mem_closedBall.mp (site_support _ _ (product_support _ hz i))
  rw [dist_eq_norm] at hi
  exact hi.trans hk

theorem slabs {x : Events n} (hx : x ∈ positiveTimes n) :
    ∃ N : ℕ, ∃ p : ℕ → Slab n, ∀ k, (p k).test = probeAt x (k+N) := by
  obtain ⟨d,hd,hb,hs⟩ := window_width hx
  let s : CompactOS.Window n :=
    ⟨fun j => x j 0 - d,fun j => x j 0 + d,fun j => sub_pos.mpr (hb j),
      fun j => by linarith,hs⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually (ge_mem_nhds hd))
  have hw (k : ℕ) : s.contains (fun i => site (x i) (k+N)) := by
    intro i y hy
    have ha := mem_closedBall.mp (site_support _ _ (subset_tsupport _ hy))
    rw [dist_eq_norm] at ha
    have hn : |y 0 - x i 0| ≤ d := (norm_le_pi_norm (y - x i) 0).trans
      (ha.trans (hN _ (Nat.le_add_left _ _)))
    obtain ⟨l,u⟩ := abs_le.mp hn
    change x i 0 - d ≤ y 0 ∧ y 0 ≤ x i 0 + d
    constructor <;> linarith
  exact ⟨N,fun k => ⟨s,fun i => site (x i) (k+N),fun _ => site_compact _ _,
    fun i y => nbump_im _ _ (y-x i),hw k⟩,fun k => test_eq x (k+N)⟩

end AllSectors.GNS

#print axioms AllSectors.GNS.site_support
#print axioms AllSectors.GNS.site_compact
#print axioms AllSectors.GNS.test_eq
#print axioms AllSectors.GNS.probe_limit
#print axioms AllSectors.GNS.slabs

end AperantonAudit
