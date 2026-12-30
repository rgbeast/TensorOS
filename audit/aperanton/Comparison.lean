module

public import Composition
public import TensorOS

@[expose] public section

/-!
# Agreement of the two reconstructions on common input

This optional client imports both developments. A channel assignment need
not preserve the actions. We compare on the explicit hypothesis that the
Euclidean functionals give the same numbers on the smaller test domain.
No spectral, holomorphic, growth or clustering condition is added.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Set Function Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open TensorWightman TensorWightman.QFT TensorOS
open TensorWightman.QFT.Scalar.TimeFirst (Test Events square spaceSq transport)
open TensorWightman.QFT.Wightman.Multiplet (multiplier phase)
open TensorWightman.QFT.Fields (Index)
open TensorWightman.QFT.ComponentData (Kernels Kinematics)
open TensorWightman.QFT.Forward (ComplexPoints afterFirst domain)
open TensorOS.Separated

namespace AperantonAudit

variable {n m : ℕ} {Tag : Type} {ρ : Tag → ℕ}

/-! ## The smaller test space is exactly the compact core away from collisions. -/

theorem test_iff (f : Test n) :
    f ∈ OffDiagSchwartzSubmodule n ↔ HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ clear n := by
  constructor
  · rintro ⟨δ,R,hδ,hR,h⟩
    constructor
    · refine (isCompact_closedBall (0 : Events n) R).of_isClosed_subset
        (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
      intro y hy
      rw [Metric.mem_closedBall,dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun i =>
        (pi_norm_le_iff_of_nonneg hR.le).mpr fun μ => ?_
      have hb : (y i μ)^2 ≤ R^2 :=
        (Finset.single_le_sum (f := fun ν => (y i ν)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)).trans ((h y hy).1 i)
      rw [Real.norm_eq_abs]
      exact le_of_sq_le_sq (by rwa [sq_abs]) hR.le
    · have hu : tsupport ⇑f ⊆ offDiagShell4D n δ :=
        closure_minimal (fun y hy => (h y hy).2) (isClosed_offDiagShell4D n δ)
      intro y hy i j he
      by_contra hn
      have hb := hu hy i j hn
      rw [he,sub_self,euclidNormSq4_zero] at hb
      exact (sq_pos_of_pos hδ).not_ge hb
  rintro ⟨hc,hs⟩
  obtain ⟨d,hd,hu⟩ := hc.exists_thickening_subset_open (clear_open n) hs
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let R := 2 * (|C|+1)
  refine ⟨min d 1,R,lt_min hd one_pos,by unfold R; positivity,?_⟩
  intro y hy
  have ht := subset_tsupport ⇑f hy
  constructor
  · intro i
    have hh : ‖y‖ ≤ C := hC y ht
    calc
      euclidNormSq4 (y i) ≤ ∑ _ : Fin 4, (|C|+1)^2 := by
        refine Finset.sum_le_sum fun μ _ => ?_
        have hh' := (norm_le_pi_norm (y i) μ).trans ((norm_le_pi_norm y i).trans hh)
        rw [Real.norm_eq_abs] at hh'
        rw [← sq_abs (y i μ)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hh'.trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))) _
      _ = R^2 := by simp [R]; ring
  · apply Shell.of_spacing
    refine ⟨lt_min hd one_pos,min_le_right _ _,?_⟩
    intro i j hij
    by_contra! hh
    obtain ⟨z,hz,hb⟩ := collision y hij
    apply off_diagonals.mpr _ hz
    apply hu
    exact Metric.mem_thickening_iff.mpr
      ⟨y,ht,by rw [dist_comm]; exact hb.trans_lt (hh.trans_le (min_le_left _ _))⟩

def flatTest (f : OffDiagSchwartzSubmodule n) : ZeroTest n :=
  ⟨f.val,flat_off fun _ h => ((test_iff _).mp f.property).2 h⟩

abbrev Agrees (M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (σ : Index ρ → FullChannelIdx4D) (X : Distributions ρ) :=
  ∀ {n : ℕ} (i : Fin n → Index ρ) (f : OffDiagSchwartzSubmodule n),
    X i (flatTest f) = M n (σ ∘ i) f

variable {S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {M : ∀ n, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ : FullChannelIdx4D → ℝ} {σ : Index ρ → FullChannelIdx4D} {X : Distributions ρ}
  {B : Kernels ρ}
  (A : MCTensorSO4System S M θ)
  (r : ∀ n (a : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    M n a (offDiagO4N n thetaMat4D F) = ((∏ j, θ (a j) : ℝ) : ℂ) * M n a F)

include A in
theorem channel_shell (e : Agrees M σ X) : ChannelShell X := by
  refine ⟨A.C_chan ∘ σ,A.p_chan ∘ σ,fun k => A.hC_chan_ge_one (σ k),?_⟩
  intro n _ i δ hδ f hc hs
  have hsub : tsupport ⇑f.val ⊆ offDiagShell4D n δ :=
    closure_minimal hs (isClosed_offDiagShell4D n δ)
  have ho : f.val ∈ OffDiagSchwartzSubmodule n := by
    apply (test_iff _).mpr
    refine ⟨hc,?_⟩
    intro y hy j k he
    by_contra hn
    have hb := hsub hy j k hn
    rw [he,sub_self,euclidNormSq4_zero] at hb
    exact (sq_pos_of_pos hδ).not_ge hb
  have h := A.hShell_growth n (σ ∘ i) hδ ⟨f.val,ho⟩ hs
  rw [← e i ⟨f.val,ho⟩] at h
  rw [← Shell.inverse_power]
  exact h

/-! ## The same tube in different coordinates. -/

def differences (z : ComplexPoints (m+1)) : ComplexPoints m :=
  fun j μ => z j.succ μ - z j.castSucc μ

lemma sign (x : Spacetime4) : minkowskiSq4 x = -square x := by
  rw [minkowskiSq4,square,spaceSq,Fin.sum_univ_three]
  change x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 =
    -(-(x 0)^2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))
  ring

lemma same_cone (x : Spacetime4) : x ∈ ForwardCone4D ↔ Timelike x := by
  simp only [ForwardCone4D,mem_ofPred,Timelike,sign,neg_pos]

lemma same_tube (z : ComplexPoints (m+1)) :
    differences z ∈ ForwardTubeSet m ↔ z ∈ tube (m+1) := by
  rw [tube_succ]
  have he (j : Fin m) : imVec4 (differences z j) =
      Forward.imagPart z j.succ - Forward.imagPart z j.castSucc := by
    funext μ
    exact Complex.sub_im _ _
  simp only [ForwardTubeSet,mem_ofPred,he,same_cone]

lemma same_wick (x : Events (m+1)) : differences (wick x) = wickDiff m x := by
  funext j μ
  by_cases h : μ = 0
  · simp [differences,wick,multiplier,wickDiff,h,mul_sub]
  simp [differences,wick,multiplier,wickDiff,h]

def liftKernel (a : Fin (m+1) → FullChannelIdx4D) (z : ComplexPoints (m+1)) :=
  mcSystemTubeKernel A r m a (differences z)

theorem lift_holomorphic (a : Fin (m+1) → FullChannelIdx4D) :
    DifferentiableOn ℂ (liftKernel A r a) (tube (m+1)) := by
  have hd : Differentiable ℂ (@differences m) := by unfold differences; fun_prop
  exact (mcSystemTubeKernel_differentiableOn A r m a).comp hd.differentiableOn
    (fun z hz => (same_tube z).mpr hz)

def weight (θ : FullChannelIdx4D → ℝ) (a : Fin n → FullChannelIdx4D) :=
  ∏ j, fullWickPhase4D (canonicalWickPhaseInr θ) (a j)

def scale (θ : FullChannelIdx4D → ℝ) (σ : Index ρ → FullChannelIdx4D)
    (i : Fin n → Index ρ) := weight θ (σ ∘ i) * factors i

/-- A single component can be compared on its own. The common data
are used only on compact tests in the chronological chamber. -/
theorem matched_tube {F : AnalyticData.Family ρ}
    (h : Matches X F) (u : Holomorphic F) (i : Fin (m+1) → Index ρ)
    (e : ∀ f, X i (flatTest f) = M _ (σ ∘ i) f) :
    EqOn (liftKernel A r (σ ∘ i)) (fun z => scale θ σ i * F i z) (tube (m+1)) := by
  let a := σ ∘ i
  let w := weight θ a
  have hk := lift_holomorphic A r a
  have hl : ContinuousOn (fun x => liftKernel A r a (wick x)) (chronological (m+1)) :=
    hk.continuousOn.comp (wick_continuous _).continuousOn (fun _ hx => wick_mem.mpr hx)
  have he : EqOn (fun x => liftKernel A r a (wick x)) (fun x => w * euclideanTrace F i x)
      (chronological (m+1)) := by
    refine recover (chronological_open _) (fun _ => chronological_injective) hl
      (continuousOn_const.mul (u.trace i)) ?_
    intro f hc hs
    have hf : f.val ∈ OffDiagSchwartzSubmodule (m+1) :=
      (test_iff _).mpr ⟨hc,fun _ ht => chronological_injective (hs ht)⟩
    let g : OffDiagSchwartzSubmodule (m+1) := ⟨f.val,hf⟩
    have ho : ∀ x, g.val x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 :=
      fun x hx j => sub_pos.mpr ((show StrictMono (fun k => x k 0) from
        hs (subset_tsupport ⇑f.val hx)) (show j.castSucc < j.succ from Fin.castSucc_lt_succ))
    have he' := (ordered A r m a g ho).2
    calc
      _ = ∫ x, g.val x * mcSystemTubeKernel A r m a (wickDiff m x) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [liftKernel,same_wick,mul_comm]
      _ = w * X i f := he'.symm.trans (congrArg (w * ·) (e g).symm)
      _ = _ := by
        rw [h i f hc hs,← integral_const_mul]
        simp only [mul_assoc]
  refine wick_unique hk ((u i).const_mul (scale θ σ i)) fun x hx => ?_
  exact (he hx).trans (mul_assoc _ _ _).symm

/-- Every common component has the same holomorphic continuation, up
to the product of the two Wick conventions. The matching hypothesis
uses just compact tests in the chronological chamber. -/
theorem tube_agreement (e : Agrees M σ X) {F : AnalyticData.Family ρ}
    (h : Matches X F) (u : Holomorphic F) (i : Fin (m+1) → Index ρ) :
    EqOn (liftKernel A r (σ ∘ i)) (fun z => scale θ σ i * F i z) (tube (m+1)) :=
  matched_tube A r h u i (e i)

/-! ## Agreement of the tempered boundary values. -/

def heights (n : ℕ) (η : Spacetime4) : Events n :=
  fun j μ => (j.val : ℝ) * η μ

theorem heights_mem {η : Spacetime4} (hη : η ∈ ForwardCone4D) (m : ℕ) :
    heights (m+1) η ∈ Forward.Directions (afterFirst (m+1)) := by
  apply directions_succ.mpr
  intro j
  have he : heights (m+1) η j.succ - heights (m+1) η j.castSucc = η := by
    funext μ
    simp [heights,add_mul]
  rw [he]
  exact (same_cone _).mp hη

lemma same_height (η : Spacetime4) (ε : ℝ) (x : Events (m+1)) :
    differences (Forward.point x (ε • heights (m+1) η)) = minkowskiTubeDiff m η ε x := by
  funext j μ
  simp [differences,Forward.point,heights,minkowskiTubeDiff]
  ring

/-- One common ray suffices because each limit has already been proved.
The result concerns all joint Schwartz tests. -/
theorem matched_succ (b : Boundary X B)
    (i : Fin (m+1) → Index ρ)
    (e : ∀ f, X i (flatTest f) = M _ (σ ∘ i) f) (f : Test (m+1)) :
    W A r (m+1) (σ ∘ i) f = scale θ σ i * B i (transport (m+1) f) := by
  obtain ⟨F,h,u⟩ := b
  have hk := matched_tube A r h (represented_holomorphic u) i e
  have hη := timeAxisEta_mem_forwardCone4D
  have ht := heights_mem hη m
  have h₁ := boundary A r m (σ ∘ i) _ hη f
  have h₂ := ((u i).boundary.ray ht f).const_mul (scale θ σ i)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Forward.evaluate,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hu := hk (Forward.point_mem x (Forward.directions_smul ht hε))
  simp only [liftKernel,same_height] at hu
  rw [hu,mul_comm (f x),mul_assoc]

theorem matched_boundary (b : Boundary X B) (h : Kinematics B)
    (i : Fin n → Index ρ)
    (e : ∀ g, X i (flatTest g) = M _ (σ ∘ i) g) (f : Test n) :
    W A r n (σ ∘ i) f = scale θ σ i * B i (transport n f) := by
  cases n with
  | succ m => exact matched_succ A r b i e f
  | zero =>
    have hv := (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel A r)
      (mcSystemTubeKernel_differentiableOn A r)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound A r)).1 (σ ∘ i) f
    have he : transport 0 f = f 0 • JointVacuum.product 0 := by
      apply SchwartzMap.ext
      intro x
      rw [smul_apply,JointVacuum.empty_product,smul_eq_mul,mul_one]
      exact congrArg f (Subsingleton.elim _ _)
    refine hv.trans ?_
    simp only [he,scale,weight,factors,Finset.prod_of_isEmpty,one_mul,map_smul,
      h.normalized,smul_eq_mul,mul_one]

theorem boundary_agreement (e : Agrees M σ X) (b : Boundary X B) (h : Kinematics B)
    (i : Fin n → Index ρ) (f : Test n) :
    W A r n (σ ∘ i) f = scale θ σ i * B i (transport n f) :=
  matched_boundary A r b h i (e i) f

/-- The canonical family obtained by the two routes. In particular the
right hand side does not depend on a choice of extension of the small
test domain within E0–E3. -/
theorem common (e : Agrees M σ X) (h : Basic X) :
    ∃! B : Kernels ρ, FullBoundary X B ∧ Kinematics B ∧ OutputGrowth B ∧
      ∀ {n : ℕ} (i : Fin n → Index ρ) (f : Test n),
        W A r n (σ ∘ i) f = scale θ σ i * B i (transport n f) := by
  obtain ⟨B,⟨b,k,g⟩,_⟩ := tensor_os_basic h ((channel_shell A e).original h)
  exact ⟨B,⟨b,k,g,boundary_agreement A r e b.ordered k⟩,fun _ hb => hb.1.unique b⟩

include A in
theorem extension_unique (e : Agrees M σ X) (h : Basic X)
    {Y : Distributions ρ} (e' : Agrees M σ Y) (h' : E1 Y) (k' : E3 Y) :
    @X = @Y := by
  obtain ⟨B,⟨b,_⟩,_⟩ := tensor_os_basic h ((channel_shell A e).original h)
  apply b.positive_unique h.invariance.translation h' k'
  intro n i f hc hs
  let g : OffDiagSchwartzSubmodule n :=
    ⟨f.val,(test_iff _).mpr ⟨hc,fun _ ht => chronological_injective (hs ht).1⟩⟩
  exact (e i g).trans (e' i g).symm

/-! ## Literal equality on ordinary tensors with the matching time phases. -/

def Compatible (θ : FullChannelIdx4D → ℝ) (σ : Index ρ → FullChannelIdx4D) :=
  ∀ k, fullWickPhase4D (canonicalWickPhaseInr θ) (σ k) * phase k = 1

theorem Compatible.unit (hc : Compatible θ σ) (i : Fin n → Index ρ) :
    scale θ σ i = 1 := by
  unfold scale weight factors
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => hc (i j)

def projected (σ : Index ρ → FullChannelIdx4D) : Kernels ρ :=
  fun {n} i => TensorWightman.QFT.Scalar.TimeFirst.pull (W A r n (σ ∘ i))

theorem projected_apply (i : Fin n → Index ρ) (f : Test n) :
    projected A r σ i (transport n f) = W A r n (σ ∘ i) f :=
  TensorWightman.QFT.Scalar.TimeFirst.pull_apply _ _

theorem compatible_projection (e : Agrees M σ X) (h : Basic X) (hc : Compatible θ σ) :
    FullBoundary X (projected A r σ) ∧ Kinematics (projected A r σ) ∧
    OutputGrowth (projected A r σ) ∧
    (E4 X ↔ ComponentData.Clustering (projected A r σ)) := by
  obtain ⟨Y,⟨b,k,g,c⟩,_⟩ := common A r e h
  have he : @Eq (Kernels ρ) (projected A r σ) Y := by
    funext n i
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨f,rfl⟩ := (transport n).surjective f
    rw [projected_apply,c i f,hc.unit,one_mul]
  rw [he]
  exact ⟨b,k,g,b.cluster_iff h⟩

/-- The common boundary limit also holds when all imaginary differences
vary independently and approach the edge tangentially. -/
theorem unrestricted_limit (e : Agrees M σ X) (h : Basic X)
    (i : Fin (m+1) → Index ρ) (f : Test (m+1)) :
    Tendsto (fun y : Events (m+1) =>
      ∫ x, f x * liftKernel A r (σ ∘ i) (Forward.point x y))
      (𝓝[Forward.Directions (afterFirst (m+1))] 0) (𝓝 (W A r (m+1) (σ ∘ i) f)) := by
  obtain ⟨B,⟨b,_,_,c⟩,_⟩ := common A r e h
  rw [c i f]
  obtain ⟨F,mf,u⟩ := b.ordered
  have hk := tube_agreement A r e mf (represented_holomorphic u) i
  apply (((u i).boundary f).const_mul (scale θ σ i)).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Forward.pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hk (Forward.point_mem x hy),mul_comm (f x),mul_assoc]

inductive Sector
  | scalar
  | stress
  | curvature

abbrev rank : Sector → ℕ
  | .scalar => 0
  | .stress => 2
  | .curvature => 4

def channel : Index rank → FullChannelIdx4D
  | ⟨.scalar,_⟩ => embedTag4D .scalar0pp
  | ⟨.stress,u⟩ => embedTag4D (.stress2pp (u 0) (u 1))
  | ⟨.curvature,u⟩ => embedTag4D (.curvQuad (u 0) (u 1) (u 2) (u 3))

lemma phase_cancel (μ : Fin 4) :
    (if μ = 0 then -Complex.I else 1) * multiplier μ = 1 := by
  by_cases h : μ = 0 <;> simp [multiplier,h,Complex.I_mul_I]

theorem channel_compatible (θ : FullChannelIdx4D → ℝ) : Compatible θ channel := by
  rintro ⟨s,u⟩
  cases s with
  | scalar => simp [channel,Wightman.Multiplet.phase,rank,tagWickPhase]
  | stress =>
    change Fin 2 → Fin 4 at u
    simp only [channel,fullWickPhase4D_tag,tagWickPhase,Wightman.Multiplet.phase,rank,Fin.prod_univ_two]
    rw [mul_mul_mul_comm,phase_cancel,phase_cancel,one_mul]
  | curvature =>
    change Fin 4 → Fin 4 at u
    simp only [channel,fullWickPhase4D_tag,tagWickPhase,Wightman.Multiplet.phase,rank,Fin.prod_univ_four]
    simp only [← mul_assoc]
    calc
      _ = ((if u 0 = 0 then -Complex.I else 1) * multiplier (u 0)) *
          ((if u 1 = 0 then -Complex.I else 1) * multiplier (u 1)) *
          ((if u 2 = 0 then -Complex.I else 1) * multiplier (u 2)) *
          ((if u 3 = 0 then -Complex.I else 1) * multiplier (u 3)) := by ac_rfl
      _ = 1 := by simp only [phase_cancel,mul_one]

/-- Joint words in one scalar, a rank-two tensor and a rank-four
tensor. Gradings, pseudotensors and the additional loop channels
are outside this specialization. -/
theorem three_sectors {Y : Distributions rank} (e : Agrees M channel Y) (h : Basic Y) :
    FullBoundary Y (projected A r channel) ∧ Kinematics (projected A r channel) ∧
    OutputGrowth (projected A r channel) ∧
    (E4 Y ↔ ComponentData.Clustering (projected A r channel)) :=
  compatible_projection A r e h (channel_compatible _)

#print axioms test_iff
#print axioms channel_shell
#print axioms same_tube
#print axioms same_wick
#print axioms matched_tube
#print axioms matched_boundary
#print axioms tube_agreement
#print axioms boundary_agreement
#print axioms common
#print axioms extension_unique
#print axioms compatible_projection
#print axioms unrestricted_limit
#print axioms three_sectors

end AperantonAudit
