module

public import CoreInput

@[expose] public section

/-!
# A clustered scalar hierarchy outside the channel growth class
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

def coreForms (M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    Shell.Forms FullChannelIdx4D :=
  fun n i => (M n i).comp (convertTest n).toLinearMap

include A

theorem native_channels : Shell.Channels (coreForms M) := by
  refine ⟨A.C_chan,A.p_chan,A.hC_chan_ge_one,?_⟩
  intro n _ i δ hδ f hs
  have hg := A.hShell_growth n i hδ (convertTest n f) (fun x h => hs x h)
  rw [← Nat.cast_sum,_root_.zpow_neg,zpow_natCast,← inv_pow] at hg
  exact hg

theorem mixed_channels (u : Shell.Mixing (Index ρ) FullChannelIdx4D) {X : Distributions ρ}
    (e : ∀ {n : ℕ} (i : Fin n → Index ρ) (f : CoreTest n),
      X i (includeTest _ f) = u.apply (coreForms M) n i f) : ChannelShell X := by
  apply Shell.core_iff.mp
  have he : (fun _ => CompactOS.restrict X) = u.apply (coreForms M) := by
    funext n i
    exact LinearMap.ext (e i)
  rw [he]
  exact (native_channels A).mix u

/-- This includes arbitrary finite complex linear combinations at
a site. There is no assumption of covariance for the substitution. -/
theorem excluded_mixture (p : ℕ) (hp : 8 < p)
    (u : Shell.Mixing (Index Scalar.rank) FullChannelIdx4D) :
    ¬ ∀ {n : ℕ} (i : Fin n → Index Scalar.rank) (f : CoreTest n),
      Gaussian.hierarchy p i (includeTest _ f) = u.apply (coreForms M) n i f :=
  fun e => hp.not_ge ((Gaussian.channel_iff p).mp (mixed_channels A u e))

theorem excluded_tag (p : ℕ) (hp : 8 < p) (σ : Index Scalar.rank → FullChannelIdx4D) :
    ¬ Agrees M σ (Gaussian.hierarchy p) :=
  fun e => hp.not_ge ((Gaussian.channel_iff p).mp (channel_shell A e))

#print axioms native_channels
#print axioms mixed_channels
#print axioms excluded_mixture
#print axioms excluded_tag

end AperantonAudit
