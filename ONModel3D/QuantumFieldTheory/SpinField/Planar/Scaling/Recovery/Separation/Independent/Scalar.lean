module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
import Mathlib.Probability.Moments.ComplexMGF

/-! The real exponential measurements determine each scalar marginal
of a supported magnetic record, also for finite tilted measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info info_le record measurable_record evaluate)

variable {μ : FieldLaw 2} {U V W : Set (Point 2)} {X Y : Field 2 → ℝ}
open ProbabilityTheory

variable {A B : Measure (Field 2)} [IsFiniteMeasure A] [IsFiniteMeasure B]

/-- Every real multiple of a supported reading is available, so the
moment generating functions coincide on the whole real line. -/
theorem scalar
    (hi : ∀ g : Window U, Integrable (fun ω : Field 2 => Real.exp (ω g.val)) A)
    (he : ∀ g : Window U,
      (∫ ω, Real.exp (ω g.val) ∂A) = ∫ ω, Real.exp (ω g.val) ∂B)
    (f : Window U) :
    A.map (fun ω => ω f.val) = B.map (fun ω => ω f.val) := by
  let X (ω : Field 2) := ω f.val
  let scale (t : ℝ) : Window U := ⟨t • f.val,
    f.property.1.smul_left (f := fun _ => t),
    (tsupport_smul_subset_right (fun _ => t) ⇑f.val).trans f.property.2⟩
  have hx (t : ℝ) (ω : Field 2) : ω (scale t).val = t * X ω :=
    map_smul ω t f.val
  have hm : mgf X A = mgf X B := by
    funext t
    simpa only [hx, mgf] using he (scale t)
  have ht : integrableExpSet X A = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    change Integrable (fun ω => Real.exp (t * X ω)) A
    simpa only [hx] using hi (scale t)
  have h₀ := congrFun hm 0
  rw [mgf_zero', mgf_zero'] at h₀
  have hz : A = 0 ↔ B = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, h₀]
  have hX : Measurable X := (continuous_eval_const f.val).measurable
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hX.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf' hm hz (show z.re ∈ interior (integrableExpSet X A) by simp [ht])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent
end
