module

public import ScalarGrowthTests
public import OSBridge

@[expose] public section

/-!
# Specialization in the production interface of OSReconstruction

OSBridge is the upstream bidirectional data conversion. In particular it
imports neither the proof of reconstruction nor the comparator solution.
-/

namespace TensorOS.ScalarCheck

/-- The exact upstream quantitative input for the qualitative conclusion. -/
theorem scalar_production : OSReconstruction.EToRStatement 3 := by
  intro S g
  obtain ⟨Z,h⟩ := scalar_comparator (OSReconstructionAudit.OS.ofProduction S)
    (OSReconstructionAudit.arityLinearGrowth.ofProduction g)
  exact ⟨Z.toProduction,(OSReconstructionAudit.wickPair_iff _ _).mp h⟩

theorem scalar_production_unique (S : OsterwalderSchraderAxioms 3)
    (g : OSLinearGrowthCondition 3 S) :
    ∃ Z : WightmanFunctions 3, IsWickRotationPair S.schwinger Z.W ∧
      ∀ V : (n : ℕ) → SchwartzNPoint 3 n → ℂ, IsWickRotationPair S.schwinger V → V = Z.W := by
  obtain ⟨Z,h,_,hu⟩ := scalar_reconstruction (OSReconstructionAudit.OS.ofProduction S)
    (OSReconstructionAudit.arityLinearGrowth.ofProduction g)
  exact ⟨Z.toProduction,(OSReconstructionAudit.wickPair_iff _ _).mp h,
    fun V hv => hu V ((OSReconstructionAudit.wickPair_iff _ _).mpr hv)⟩

/-- Including the literal coordinate seminorms, the factorial-only input,
the quadratic-exponential output and uniqueness as a family. -/
theorem scalar_production_os_ii : OSReconstruction.EToROSIIStatement 3 := by
  intro S g
  obtain ⟨Z,h,hg,hu⟩ := scalar_comparator_os_ii (OSReconstructionAudit.OS.ofProduction S)
    (OSReconstructionAudit.originalGrowth.ofProduction g)
  exact ⟨Z.toProduction,(OSReconstructionAudit.wickPair_iff _ _).mp h,
    (OSReconstructionAudit.outputGrowth_iff 3 _).mp hg,
    fun V hv => hu V ((OSReconstructionAudit.wickPair_iff _ _).mpr hv)⟩

/-- The production statement takes the reverse constructor as a parameter. -/
noncomputable def tensorSchwinger (W : WightmanFunctions 3) : SchwingerFunctions 3 :=
  schwinger (OSReconstructionAudit.Wightman.ofProduction W)

/-- Exact reverse statement for our constructor on the upstream flat test space. -/
theorem scalar_production_reverse : OSReconstruction.RToEStatement 3 tensorSchwinger := by
  intro W
  obtain ⟨S,he,hp,_⟩ := scalar_reverse (OSReconstructionAudit.Wightman.ofProduction W)
  exact ⟨S.toProduction,he,(OSReconstructionAudit.wickPair_iff _ _).mp hp⟩

/-- Any OS family paired with the specified Wightman functions is the
tensor construction. The upstream definition places no field equation
on the off-tube values of its witness. -/
theorem scalar_production_pair_iff (S : OsterwalderSchraderAxioms 3)
    (W : WightmanFunctions 3) :
    IsWickRotationPair S.S W.W ↔ S.S = tensorSchwinger W :=
  (OSReconstructionAudit.wickPair_iff S.S W.W).symm.trans
    (scalar_pair_iff (OSReconstructionAudit.OS.ofProduction S)
      (OSReconstructionAudit.Wightman.ofProduction W))

/-- The reverse statement characterizes a unique reconstruction function. -/
theorem scalar_production_constructor_iff
    (R : WightmanFunctions 3 → SchwingerFunctions 3) :
    OSReconstruction.RToEStatement 3 R ↔ R = tensorSchwinger := by
  constructor
  · intro h
    funext W
    obtain ⟨S,he,hp⟩ := h W
    exact he.symm.trans ((scalar_production_pair_iff S W).mp hp)
  · rintro rfl
    exact scalar_production_reverse

/-- Necessary and sufficient conditions in the upstream scalar vocabulary.
Only the countable family of measurements and normalization are added to OS. -/
theorem scalar_production_samples_iff (S : OsterwalderSchraderAxioms 3) :
    samples S.S ↔ ∃ W : WightmanFunctions 3, IsWickRotationPair S.S W.W := by
  rw [show samples S.S ↔ _ from scalar_samples_iff (OSReconstructionAudit.OS.ofProduction S)]
  constructor
  · rintro ⟨W,hW⟩
    exact ⟨W.toProduction,(OSReconstructionAudit.wickPair_iff _ _).mp hW⟩
  · rintro ⟨W,hW⟩
    exact ⟨OSReconstructionAudit.Wightman.ofProduction W,
      (OSReconstructionAudit.wickPair_iff _ _).mpr hW⟩

/-- The quantitative conclusion from the uniform diagonal measurements. -/
theorem scalar_production_diagonal (S : OsterwalderSchraderAxioms 3) (h : diagonals S.S) :
    ∃ W : WightmanFunctions 3, IsWickRotationPair S.S W.W ∧
      OSReconstruction.OSIIWightmanGrowthCondition 3 W.W ∧
      ∀ V : (n : ℕ) → SchwartzNPoint 3 n → ℂ, IsWickRotationPair S.S V → V = W.W := by
  obtain ⟨W,hW,g,hu⟩ := scalar_diagonal (OSReconstructionAudit.OS.ofProduction S) h
  exact ⟨W.toProduction,(OSReconstructionAudit.wickPair_iff _ _).mp hW,
    (OSReconstructionAudit.outputGrowth_iff 3 _).mp g,
    fun V hv => hu V ((OSReconstructionAudit.wickPair_iff _ _).mpr hv)⟩

/-- The exact growth structure is data. Its existence is what the
pointwise criterion tests. -/
theorem production_growth_iff (S : OsterwalderSchraderAxioms 3) :
    Nonempty (OSReconstructionAudit.originalGrowth (OSReconstructionAudit.OS.ofProduction S)) ↔
      Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  ⟨fun ⟨g⟩ => ⟨g.toProduction⟩,
    fun ⟨g⟩ => ⟨OSReconstructionAudit.originalGrowth.ofProduction g⟩⟩

theorem scalar_production_diagonal_iff (S : OsterwalderSchraderAxioms 3) :
    diagonals S.S ↔ Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  (scalar_diagonal_iff (OSReconstructionAudit.OS.ofProduction S)).trans (production_growth_iff S)

theorem scalar_production_integer_iff (S : OsterwalderSchraderAxioms 3)
    (P : RealDiagonal.ProbeFamily) :
    integerPackets P S.S ↔ Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  (scalar_integer_iff (OSReconstructionAudit.OS.ofProduction S) P).trans (production_growth_iff S)

theorem scalar_production_mesh_iff (S : OsterwalderSchraderAxioms 3) :
    meshPackets S.S ↔ Nonempty (OSReconstruction.OSIIOriginalLinearGrowthCondition 3 S) :=
  (scalar_mesh_iff (OSReconstructionAudit.OS.ofProduction S)).trans (production_growth_iff S)

#print axioms scalar_production_mesh_iff
#print axioms production_growth_iff
#print axioms scalar_production_diagonal_iff
#print axioms scalar_production_integer_iff
#print axioms scalar_production_samples_iff
#print axioms scalar_production_diagonal
#print axioms scalar_production_constructor_iff
#print axioms scalar_production_pair_iff
#print axioms scalar_production_reverse
#print axioms scalar_production_os_ii
#print axioms scalar_production
#print axioms scalar_production_unique

end TensorOS.ScalarCheck
