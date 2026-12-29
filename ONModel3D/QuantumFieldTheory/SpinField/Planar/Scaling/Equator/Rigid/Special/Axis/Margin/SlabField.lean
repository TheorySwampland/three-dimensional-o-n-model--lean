module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.L2Space

/-! A compact magnetic test is a vector in the local information subspace of the Euclidean field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Critical QFTInfra.Foundation
open Recovery.Strong.Magnetic (info evaluate)

variable {μ : FieldLaw 2} {M : MomentFamily 2}

@[expose] def fieldRead (F : RealTest) (ω : Field 2) : ℂ := ω (componentTest 0 F)

theorem fieldRead_memLp (hm : RepresentsMoments μ M) (F : RealTest) :
    MemLp (fieldRead F) 2 μ.toMeasure := by
  have hc : Continuous (fieldRead F) :=
    Complex.continuous_ofReal.comp (continuous_eval_const (componentTest 0 F))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [fieldRead, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [Fin.prod_univ_two, ← sq] using (hm 2 (fun _ => 0) (fun _ => F)).1

def fieldLeg (hm : RepresentsMoments μ M) (F : RealTest) : Lp ℂ 2 μ.toMeasure :=
  (fieldRead_memLp hm F).toLp _

theorem fieldLeg_apply (hm : RepresentsMoments μ M) (F : RealTest) :
    ⇑(fieldLeg hm F) =ᵐ[μ.toMeasure] fieldRead F :=
  (fieldRead_memLp hm F).coeFn_toLp

theorem fieldLeg_mem_lpMeas (hm : RepresentsMoments μ M) {F : RealTest} {U : Set (Point 2)}
    (hc : HasCompactSupport ⇑F) (hs : tsupport ⇑F ⊆ U) :
    fieldLeg hm F ∈ lpMeas ℂ ℂ (info U) 2 μ.toMeasure := by
  have ht : tsupport ⇑(componentTest (N := 2) 0 F) ⊆ tsupport ⇑F :=
    tsupport_comp_subset (g := fun t : ℝ => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (zero_smul _ _) F
  have hv := evaluate (U := U) (hc.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)
  have hread : Measurable[info U] (fieldRead F) :=
    Complex.continuous_ofReal.measurable.comp hv
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hread.stronglyMeasurable.aestronglyMeasurable.congr (fieldLeg_apply hm F).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
