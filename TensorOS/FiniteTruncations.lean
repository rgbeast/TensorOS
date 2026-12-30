module

public import TensorOS.EuclideanInversion
public import TensorOS.GappedReconstruction
public import TensorWightman.FiniteIdentities

@[expose] public section

/-!
# Preservation of finite truncations by reconstruction

Equality of ordered probe values through a fixed order suffices to
transfer all joint distributions through that same order. The reverse
sequence also preserves every order, including order zero.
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
open JointVacuum (Model)
open scoped InnerProductSpace
open JointVacuum (join_order)
variable {Tag : Type} {r : Tag → ℕ} {n : ℕ}
variable {S : Distributions r} {A : Schwinger r}
variable {s t μ : ℝ}
variable {B : Kernels r}
open JointVacuum (JointTest)
open ComponentData (SameThrough)
namespace SchwingerRange

def ofTests (h : Basic S) (g : SampleBound S) (c : TimeSmall S s) (hs : 0 < s) :
    SchwingerRange r :=
  ⟨S,h.with_cluster ((h.cluster_iff hs).mp c),
    (sample_iff_laplace h.normalized h.invariance h.positive).mp g⟩

def ofGrowth (h : Euclidean S) (g : OSGrowth S) : SchwingerRange r :=
  ⟨S,h,g.laplace h.normalized h.invariance h.positive⟩

variable (x y : SchwingerRange r) {d : ℕ}

def kernels : Kernels r := ((tensorEquiv r).symm x).val

theorem axioms : WightmanAxioms x.kernels := ((tensorEquiv r).symm x).property

theorem boundary : FullBoundary x.val x.kernels :=
  (tensorEquiv_iff _ x).mp ((tensorEquiv r).apply_symm_apply x)

theorem limit (i : Fin n → Index r) (F : JointTest n) :
    Tendsto (fun k => (factors i)⁻¹ * x.val i (Laplace.inverseTest F k)) atTop
      (𝓝 (x.kernels i F)) :=
  x.boundary.inversion x.axioms i F

def SameProbes (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ (i : Fin n → Index r) (k : ℕ),
    x.val i (Laplace.probe n k) = y.val i (Laplace.probe n k)

def SameOrders (d : ℕ) : Prop :=
  ∀ {n : ℕ}, n ≤ d → ∀ i : Fin n → Index r, x.val i = y.val i

variable {x y}

theorem SameProbes.through (h : SameProbes x y d) : SameThrough x.kernels y.kernels d := by
  intro n hn i
  apply ContinuousLinearMap.ext
  intro F
  refine tendsto_nhds_unique (x.limit i F) ((y.limit i F).congr' ?_)
  filter_upwards with k
  rw [Laplace.inverseTest,h hn i]

theorem orders_of_through (h : SameThrough x.kernels y.kernels d) : SameOrders x y d := by
  intro n hn i
  apply ContinuousLinearMap.ext
  intro f
  refine tendsto_nhds_unique (x.boundary.euclidean_limit x.axioms i f)
    ((y.boundary.euclidean_limit y.axioms i f).congr' ?_)
  filter_upwards with k
  unfold euclideanApprox Separated.gather Separated.fromOrdered
  simp only [Separated.Chart.value,euclideanTrace,AnalyticData.canonical,h hn]

theorem SameOrders.probes (h : SameOrders x y d) : SameProbes x y d :=
  fun hn i k => DFunLike.congr_fun (h hn i) (Laplace.probe _ k)

theorem probes_iff : SameProbes x y d ↔ SameThrough x.kernels y.kernels d :=
  ⟨fun h => h.through,fun h => SameOrders.probes (orders_of_through h)⟩

theorem orders_iff : SameOrders x y d ↔ SameThrough x.kernels y.kernels d :=
  ⟨fun h => SameProbes.through h.probes,orders_of_through⟩

end SchwingerRange

end TensorOS
