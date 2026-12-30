module

public import ScalarSamples
public import TensorOS.MeshCriterion

@[expose] public section

/-!
# Testing the original scalar growth record by even-order readings

The conditions include the vacuum normalization stored in the external
growth record. The arity bounds use only diagonal packet squares.
-/

noncomputable section
open Set Filter Topology
open TensorWightman TensorWightman.QFT
open TensorWightman.QFT.Scalar.TimeFirst

namespace TensorOS.ScalarCheck
open OSReconstructionAudit (OS SchwingerFamily originalGrowth)
open Scalar (label)
open RealDiagonal (ProbeFamily)
variable (A : OS 3)

/-- A dictionary with fixed radii and one integer inequality for each
target and resolution. All tests belong to the scalar interface. -/
def integerPackets (P : ProbeFamily) (F : SchwingerFamily 3) : Prop :=
  (∀ f, F 0 f = f.val 0) ∧
  ∃ C b : ℕ, ∀ n : ℕ, 0 < n → ∀ t ∈ RealDiagonal.grid n, ∀ k,
    ⌊‖F (n+n) (P.test t k)‖⌋₊ ≤ (C * ⌈RealDiagonal.budget t⌉₊ ^ b)^(n+n)

lemma input_original_iff : Nonempty (originalGrowth A) ↔
    Normalized (scalar A) ∧ OriginalGrowth (scalar A) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨fun _ => g.normalized_zero,input_original A g⟩
  · rintro ⟨u,g⟩
    obtain ⟨s,α,γ,hs,ha,hb⟩ := g univ finite_univ
    refine ⟨⟨u (fun _ => label),s,hs,α,γ,ha,?_⟩⟩
    intro n hn f
    exact hb hn (fun _ => label) (fun _ => mem_univ _) f

theorem scalar_diagonal_iff : diagonals A.S ↔ Nonempty (originalGrowth A) := by
  rw [input_original_iff]
  constructor
  · rintro ⟨u,C,b,h⟩
    have e : Basic (scalar A) := ⟨fun _ => u,invariance A,reflection A,symmetry A⟩
    refine ⟨e.normalized,(diagonal_original_iff e).mp ?_⟩
    exact fun _ _ => ⟨C,b,fun {n} hn _ _ => h n hn⟩
  · rintro ⟨u,g⟩
    have d := g.linear.diagonal u (invariance A) (reflection A)
    obtain ⟨C,b,h⟩ := d univ finite_univ
    exact ⟨u (fun _ => label),C,b,fun _ hn =>
      h hn (fun _ => label) (fun _ => mem_univ _)⟩

theorem scalar_integer_iff (P : ProbeFamily) :
    integerPackets P A.S ↔ Nonempty (originalGrowth A) := by
  rw [input_original_iff]
  constructor
  · rintro ⟨u,C,b,h⟩
    have e : Basic (scalar A) := ⟨fun _ => u,invariance A,reflection A,symmetry A⟩
    refine ⟨e.normalized,(integer_growth_iff e P).mp ?_⟩
    exact fun _ _ => ⟨C,b,fun {n} hn _ _ => h n hn⟩
  · rintro ⟨u,g⟩
    have e : Basic (scalar A) := ⟨u,invariance A,reflection A,symmetry A⟩
    obtain ⟨C,b,h⟩ := (integer_growth_iff e P).mpr g univ finite_univ
    exact ⟨u (fun _ => label),C,b,fun _ hn =>
      h hn (fun _ => label) (fun _ => mem_univ _)⟩

/-- An explicit finite list of integer inequalities at each level, for
a scalar field. The same two constants must work at unbounded levels. -/
def meshPackets (F : SchwingerFamily 3) : Prop :=
  (∀ f, F 0 f = f.val 0) ∧
  ∃ C b : ℕ, ∃ᶠ k in atTop, ∀ n ∈ Icc 1 (k+1), ∀ t ∈ RealDiagonal.Mesh.level k n,
    min ⌊‖F (n+n) (ProbeFamily.standard.test t k)‖⌋₊ k ≤
      (C * ⌈RealDiagonal.budget t⌉₊ ^ b)^(n+n)

theorem scalar_mesh_iff : meshPackets A.S ↔ Nonempty (originalGrowth A) := by
  rw [input_original_iff]
  constructor
  · rintro ⟨u,C,b,h⟩
    have e : Basic (scalar A) := ⟨fun _ => u,invariance A,reflection A,symmetry A⟩
    refine ⟨e.normalized,(cofinal_levels_iff e ProbeFamily.standard tendsto_id).mp ?_⟩
    intro T ht
    refine ⟨C,b,h.mono ?_⟩
    rintro k hk ⟨n,i,t⟩ ⟨hn,_,hm⟩
    exact hk n hn t hm
  · rintro ⟨u,g⟩
    have e : Basic (scalar A) := ⟨u,invariance A,reflection A,symmetry A⟩
    obtain ⟨C,b,h⟩ := (cofinal_levels_iff e ProbeFamily.standard tendsto_id).mpr g
      univ finite_univ
    refine ⟨u (fun _ => label),C,b,h.mono ?_⟩
    exact fun _ hk n hn t hm =>
      hk ⟨n,fun _ => label,t⟩ ⟨hn,fun _ => mem_univ _,hm⟩

#print axioms scalar_mesh_iff
#print axioms input_original_iff
#print axioms scalar_diagonal_iff
#print axioms scalar_integer_iff

end TensorOS.ScalarCheck
