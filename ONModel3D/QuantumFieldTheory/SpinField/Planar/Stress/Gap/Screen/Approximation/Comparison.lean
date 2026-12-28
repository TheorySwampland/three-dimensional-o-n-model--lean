module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! # Scaling the table unit at every integer radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C δ ε : ℝ}
    {k A d r n : ℕ}

theorem unit_mono (hν : IsFreeBoundaryState betaChi ν) :
    Monotone (Report.unit ν) := by
  intro r s h
  exact Real.sqrt_le_sqrt (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 3)
    (Threshold.boxSum_mono hν h) (Threshold.boxSum_pos hν _).le (by positivity))

theorem unit_comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop, (Report.unit ν r)⁻¹ ≤ L * Report.scale z r := by
  have hv : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨L,hL,hb⟩ := Report.unit_bound hν hS h (n := id) tendsto_id hv
  refine ⟨L,hL,?_⟩
  filter_upwards [hb, (Report.size_grows (n := id) tendsto_id hv).eventually
    (eventually_gt_atTop 0)] with r hr hs
  have hc : Report.size (1/64) r ≤ r := by
    have he := Nat.floor_le (show 0 ≤ (1/64:ℝ)*r by positivity)
    have hm : (64:ℝ) * ⌊(1/64:ℝ)*r⌋₊ ≤ r := by linarith only [he]
    exact_mod_cast hm
  exact (inv_anti₀ (Report.unit_pos hν hs) (unit_mono hν hc)).trans hr

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
