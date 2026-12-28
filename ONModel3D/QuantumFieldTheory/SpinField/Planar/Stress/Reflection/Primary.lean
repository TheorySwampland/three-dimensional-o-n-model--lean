module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Motion

/-! # A single inversion condition for the full primary law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- Translation and inversion generate the finite primary law, including
the local frames in tensor slots. No differentiability of the kernel or
control of its values at coincident points is required here. -/
theorem primary_iff_translation_inversion :
    G.IsPrimary (fun _ => Δ) ↔ Mirror.Translates G ∧ Mirror.Inverts G Δ := by
  constructor
  · intro h
    refine ⟨fun n l x hx b => ?_, fun n l x hx => (h n l x hx).2⟩
    simpa only [Function.comp_def, Mirror.transform_one, Matrix.one_mulVec,
      one_smul, Real.one_rpow, one_mul] using (h n l x hx).1 1 b 1 (by simp) one_pos
  · rintro ⟨ht, hi⟩ n l x hx
    refine ⟨?_, hi n l x hx⟩
    intro Q b r hQ hr
    have hd : Function.Injective (fun i => r • Q.mulVec (x i)) := by
      simpa only [Function.comp_def, StressTensor.Primary.move, add_zero] using
        (StressTensor.Primary.move_injective hQ 0 hr).comp hx
    exact (ht n _ _ hd b).trans (Mirror.similarity ht hi hQ hr n l x hx)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {z : Spacing → Spacing} {D : Calibration}

/-- The common reference limit supplies the translation clause. -/
theorem ReferenceValue.primary_iff (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) :
    G.IsPrimary (fun _ => Δ) ↔ Mirror.Inverts G Δ := by
  rw [primary_iff_translation_inversion, and_iff_right (h.translates hν)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
