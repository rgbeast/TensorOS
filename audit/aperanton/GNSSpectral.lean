module

public import GNSSystem
public import TensorWightman.LocalSpectrum

@[expose] public section

/-!
# The physical Fourier transform and the heat kernel are one holomorphic function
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


open scoped Real
open TensorWightman.QFT.Reeh (laplace laplace_hol osc Hol)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (d : Last.Data E)

def diagonal (u : E) : ℂ → ℂ :=
  laplace (d.J.diagonal u) (fun _ => 1) (fun p => p 3)

theorem hol (u : E) : Hol (diagonal d u) := by
  apply laplace_hol (integrable_const _) (by fun_prop)
  filter_upwards [d.ae_future u] with p hp
  exact (norm_nonneg _).trans hp

theorem at_heat (u : E) (t : ℝ) (ht : 0 ≤ t) :
    diagonal d u (t * Complex.I) = ⟪u,d.heat t u⟫_ℂ := by
  rw [d.heat_laplace ht,diagonal,laplace]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := d.J.diagonal u)
    (f := fun p => Real.exp (-(t*p 3))))
  apply integral_congr_ae
  filter_upwards with p
  change _ = ((Real.exp (-(t*p 3))) : ℂ)
  rw [one_mul,osc,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  rw [mul_mul_mul_comm,Complex.I_mul_I,mul_neg_one]

theorem at_time (u : E) (t : ℝ) :
    diagonal d u t = ⟪u,d.M.shift (Last.pos (t,0)) u⟫_ℂ := by
  refine Eq.trans ?_ (d.spectralRepresentation u (Last.pos (t,0)))
  rw [Last.charFun,diagonal,laplace]
  apply integral_congr_ae
  filter_upwards with p
  rw [one_mul,osc,Last.pairing]
  change Complex.exp ((t:ℂ) * (p 3 * Complex.I)) =
    Complex.exp (↑(t * p 3 - Pairing.dot 0 (Last.mom p).2) * Complex.I)
  simp [Pairing.dot,mul_assoc]

theorem imaginary_time (u : E) :
    DifferentiableOn ℂ (fun z => diagonal d u (z * Complex.I)) right := by
  apply (hol d u).diff.comp (differentiableOn_id.mul_const Complex.I)
  intro z hz
  simpa only [id_eq,Reeh.upper,mem_ofPred_eq,Complex.mul_I_im] using!
    (show 0 < z.re from hz)

theorem spectral_limit (u : E) (t : ℝ) :
    Tendsto (fun s : ℝ => diagonal d u ((⟨s,-t⟩ : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ⟪u,d.M.shift (Last.pos (t,0)) u⟫_ℂ) := by
  rw [← at_time]
  refine ((hol d u).cont (t:ℂ) (Reeh.real_mem t)).tendsto.comp (f := fun s : ℝ => (⟨s,-t⟩ : ℂ) * Complex.I) ?_
  apply tendsto_nhdsWithin_iff.mpr
  have hh : Continuous (fun s : ℝ => (⟨s,-t⟩ : ℂ) * Complex.I) :=
    (continuous_mk_left _).mul continuous_const
  refine ⟨?_,?_⟩
  · have he : (⟨0,-t⟩ : ℂ) * Complex.I = (t:ℂ) := by apply Complex.ext <;> simp
    simpa only [he] using! (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with s hs
  show 0 ≤ ((⟨s,-t⟩ : ℂ) * Complex.I).im
  rw [Complex.mul_I_im]
  exact le_of_lt hs

end AllSectors.GNS

#print axioms AllSectors.GNS.hol
#print axioms AllSectors.GNS.at_heat
#print axioms AllSectors.GNS.at_time
#print axioms AllSectors.GNS.imaginary_time
#print axioms AllSectors.GNS.spectral_limit

end AperantonAudit
