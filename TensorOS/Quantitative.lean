module

public import TensorOS.FullPairing
public import TensorOS.SchwartzGrowth
public import TensorOS.TemporalTrace

@[expose] public section

/-!
# Quantitative tensor reconstruction from the OS II growth bound

The estimates use the time-first square of Schwartz seminorms through
order n*w. The proof needs no uniformity in the number of species.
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
open MeasureTheory
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r} {G : Chronos.Family r}
    {B W : Kernels r}

/-- Undo the Euclidean phase from the temporal trace. -/
def physical (B : Kernels r) : Kernels r := fun i => (factors i)⁻¹ • B i

theorem WightmanGrowth.physical (h : WightmanGrowth B) :
    WightmanGrowth (TensorOS.physical B) := by
  intro T ht
  obtain ⟨D,w,hd,hw,hb⟩ := h T ht
  refine ⟨D,w,hd,hw,?_⟩
  intro n hn i hi f
  change ‖(factors i)⁻¹ * B i (transport n f)‖ ≤ _
  rw [norm_mul,norm_inv,Separated.factors_norm,inv_one,one_mul]
  exact hb hn i hi f

theorem TimeBoundary.physical_boundary (h : TimeBoundary A G B) (ha : OrderedDensity S A)
    (e : E1 S) : Boundary S (physical B) := by
  have hs : ∀ {n : ℕ} (i : Fin n → Index r), Forward.Supported (afterFirst n) (B i) :=
    h.spectrum (h.stable ha e)
  refine ⟨AnalyticData.canonical (physical B),?_,?_⟩
  · intro n i f hc he
    rw [ha.pairing i _ hc he]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : f.val x = 0
    · simp [hx]
    have hh := (h i).2.recover (h i).1 (hs i) (factors i)⁻¹ (he (subset_tsupport _ hx))
    change A i x * f.val x = (factors i * Forward.kernel (afterFirst n)
      ((factors i)⁻¹ • B i) (wick x)) * f.val x
    erw [← hh,mul_inv_cancel_left₀ (factors_ne _)]
  · intro n i
    have hb := Chronos.supported_smul (hs i) (factors i)⁻¹
    exact ⟨hb,hb.full_boundary,fun _ _ => rfl⟩

theorem SiteGrowth.continues (g : SiteGrowth S) (unit : Normalized S) (e : E1 S)
    (hp : E2 S) (i : Fin n → Index r) :
    Chronos.Continues (recovered S i) (Chronos.extension (recovered S) i) := by
  refine Chronos.continues_iff.mpr ⟨(hp.temporal unit e).2 i,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact (Chronos.empty _ _).bound
  obtain ⟨D,q,hD,_,h⟩ :=
    g.uniform_temporal unit e hp (Set.range fun j => (i j).1) (Set.finite_range _)
  exact ⟨D^(n^2),q*n,pow_pos (zero_lt_one.trans_le hD) _,h hn i (fun j => mem_range_self j)⟩

/-- The ordered real-point estimates alone supply the uniform spectral
boundary. Symmetry and clustering are needed only for the remaining axioms. -/
theorem SiteGrowth.boundary (g : SiteGrowth S) (unit : Normalized S)
    (e : E1 S) (hp : E2 S) : ∃ B : Kernels r, Boundary S B ∧ WightmanGrowth B := by
  let A : Schwinger r := recovered S
  let G : Chronos.Family r := Chronos.extension A
  have ha : OrderedDensity S A := hp.ordered unit e
  have hg : ∀ {n : ℕ} (i : Fin n → Index r), Chronos.Continues (A i) (G i) :=
    fun i => g.continues unit e hp i
  choose V hV using fun (n : ℕ) (i : Fin n → Index r) => (hg i).tempered.exists
  let B : Kernels r := fun {n} i => V n i
  have ht : TimeBoundary A G B := fun i => ⟨hg i,hV _ i⟩
  have hh : WightmanGrowth B := ht.growth (g.uniform_temporal unit e hp)
  exact ⟨physical B,ht.physical_boundary ha e,hh.physical⟩

/-- The uniform estimate is a property of every spectral boundary with
the prescribed compact ordered Wick values. No use of E3 or E4. -/
theorem Boundary.growth (h : Boundary S W) (g : OSGrowth S) (unit : Normalized S)
    (e : E1 S) (hp : E2 S) : WightmanGrowth W := by
  obtain ⟨B,hB,hw⟩ := (g.sites unit e hp).boundary unit e hp
  exact (hB.unique h) ▸ hw

theorem tensor_os_sites (e : Euclidean S) (g : SiteGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ WightmanGrowth B := by
  obtain ⟨B,hB,hw⟩ := g.boundary e.normalized e.invariance e.positive
  have hb := hB.full e.invariance e.symmetry
  obtain ⟨F,hm,hr⟩ := hB
  have he : Extends S := extends_iff.mpr ⟨F,hm,fun i =>
    AnalyticData.controlled_iff.mpr ⟨B i,hr i,fun _ k => k.boundary.unique (hr i).boundary⟩⟩
  obtain ⟨D,⟨hd,h⟩,_⟩ := e.reconstruct he
  exact ⟨B,⟨hb,(hd.unique hb.ordered) ▸ h,hw⟩,fun _ k => k.1.unique hb⟩

/-- E' to R' using arity-linear Schwartz orders in the original event
coordinates. The Wick identity holds on the full flat test space. -/
theorem tensor_os_ii (e : Euclidean S) (g : OSGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ WightmanGrowth B :=
  tensor_os_sites e (g.sites e.normalized e.invariance e.positive)

end TensorOS
