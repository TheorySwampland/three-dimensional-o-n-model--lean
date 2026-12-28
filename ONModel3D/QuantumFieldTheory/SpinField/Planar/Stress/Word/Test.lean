module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reference

/-!
# Two fixed tests for constant normalization

Given a calibrated lattice stress tensor, the full replacement conclusion
can be checked on a single three-point word for each cubic type. In this
criterion the other component's constant never enters the reading.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {l l' : Part → ℝ}

/-- The constant of the other cubic component does not enter this test. -/
theorem referenceTest_congr {c : Part} (e : l c = l' c) :
    ReferenceTest ν Δ B z G D l c ↔ ReferenceTest ν Δ B z G D l' c := by
  simp only [ReferenceTest, word_probe_pair, multiplier, constantNormalization, e]

/-- A reciprocal mesh and one reference word per type determine all constant
normalizations, even for mixed words, position differences and contacts. -/
theorem IsLatticeStressTensor.constant_iff_referenceTest
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) :
    HasConstantNormalization ν S z Δ B G T D l ↔ ∀ c, ReferenceTest ν Δ B z G D l c := by
  refine ⟨fun h' => referenceTest_of_separated h.calibrated
    (h'.limits _ integerMesh_vanishing).1, fun ht => ?_⟩
  have hc (c : Part) := constant_of_referenceTest h.calibrated (h.limits _ integerMesh_vanishing).1
    (h.continuum.magnetization 2) h.continuum.threePoint hK hd (ht c)
  exact h.constant_of_tendsto hS (fun c => (hc c).1) (fun c => (hc c).2)

/-- The two scalar tests may be solved independently, with no preliminary
sign assumption on their candidate constants. -/
theorem IsLatticeStressTensor.exists_constant_iff_referenceTest
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) :
    (∃ l, HasConstantNormalization ν S z Δ B G T D l) ↔
      ∀ c : Part, ∃ r : ℝ, ReferenceTest ν Δ B z G D (fun _ => r) c := by
  constructor
  · rintro ⟨l, hl⟩ c
    refine ⟨l c, (referenceTest_congr (l := l) (l' := fun _ => l c) rfl).mp ?_⟩
    exact (h.constant_iff_referenceTest hS hK hd).mp hl c
  · intro ht
    choose l hl using ht
    refine ⟨l, (h.constant_iff_referenceTest hS hK hd).mpr fun c => ?_⟩
    exact (referenceTest_congr (l := fun _ => l c) (l' := l) rfl).mp (hl c)

/-- The measured lattice limits make all other meshes redundant in the test. -/
theorem IsLatticeStressTensor.constant_iff_separated_integerMesh
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D) (hS : IsRawField S)
    (hK : UnitTwoPoint K Δ) (hd : 0 < Δ) :
    HasConstantNormalization ν S z Δ B G T D l ↔
      Separated ν Δ B z (constantNormalization D l) (correlations G) integerMesh :=
  ⟨fun h' => (h'.limits _ integerMesh_vanishing).1, fun hs =>
    (h.constant_iff_referenceTest hS hK hd).mpr (referenceTest_of_separated h.calibrated hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
