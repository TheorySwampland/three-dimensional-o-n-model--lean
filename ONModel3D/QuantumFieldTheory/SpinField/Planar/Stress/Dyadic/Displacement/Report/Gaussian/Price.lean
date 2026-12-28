module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Numerator

/-!
# One positive excess density moment controls all attenuations
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Table I} {f : Table I → ℝ} {C H p M : ℝ}

def density (μ : Measure Ω) (S : Ω → Table I) : Table I → ℝ :=
  numerator μ S (fun _ => 1)

theorem unit : Test (fun _ : Ω => (1:ℝ)) 1 :=
  ⟨measurable_const,fun _ => (abs_one).le⟩

theorem density_nonneg (μ : Measure Ω) (S : Ω → Table I) (z : Table I) :
    0 ≤ density μ S z :=
  integral_nonneg fun _ => mul_nonneg zero_le_one (likelihood_pos _ _).le

theorem density_integrable (hS : Measurable S) :
    Integrable (density μ S) (law I) :=
  integral_numerator hS unit

theorem density_read (hS : Measurable S) (hf : Test f M) :
    (∫ z, density μ S z * f z ∂law I) = ∫ σ, smooth f (S σ) ∂μ := by
  simpa only [density,one_mul] using numerator_read (μ := μ) hS unit hf

theorem size_le_density (hS : Measurable S) (hf : Test f M) :
    size μ S f ≤ ∫ z, density μ S z * |f z| ∂law I := by
  have hh : Test (fun z => |f z|) M := ⟨hf.1.abs,fun z => (abs_abs _).trans_le (hf.2 z)⟩
  rw [density_read hS hh]
  refine integral_mono (integrable_test hS hf).abs (integrable_test hS hh) fun σ => ?_
  exact abs_integral_le_integral_abs

/-- A common order and bound are used over all tables at a fixed
measurement precision. -/
def Moment (μ : Measure Ω) (S : Ω → Table I) (p C : ℝ) : Prop :=
  Integrable (fun z => density μ S z ^ (p+1)) (law I) ∧
  (∫ z, density μ S z ^ (p+1) ∂law I) ≤ C

theorem Moment.cost (h : Moment μ S p C) (hS : Measurable S) (hC : 1 ≤ C)
    (hp : 0 < p) (hH : 0 < H) (hs : 16 ≤ H ^ p) :
    Gaussian.cost μ S C H := by
  intro N B b hB hb f hf he
  exact (size_le_density hS hf).trans (truncation (density_nonneg μ S)
    (density_integrable hS) hp hH hs h.1 hC h.2 N hB hb hf he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
