module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The reflection lower bound of os/reflection.md (3) at the separation
3R used in large-charge/foldcharge.md (2). All estimates use the prefix
ending at R, including those on the larger reflection cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory Filter NonGaussian
open NonGaussian.Bridge.Prediction (Side)
open Scaling.Endpoint (power_eq)
open Lower (faceFactor faceFactor_pos)

theorem axial_lower {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 16 ≤ R →
      c ≤ prefixMaximum ν R * (R : ℝ) ^ (3 / 2 : ℝ) * Threshold.axial ν (3 * R) := by
  obtain ⟨C, hC, hf⟩ := Scaling.fold_bound hν
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have hK := faceFactor_pos
  refine ⟨min (1 / (C * 6 * faceFactor)) (Threshold.axial ν (3 * N)),
    lt_min (by positivity) (Threshold.axial_pos hν _), fun R hR => ?_⟩
  have hr : 0 < R := by omega
  rw [← power_eq hr]
  by_cases h : N ≤ 64 * R
  · refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀' (by positivity)]
    refine (hN (64 * R) h).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun e _ => Lower.face hν hr e)) hC.le).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Side = 6 by decide]
    push_cast
    ring
  exact (min_le_right _ _).trans ((Threshold.axial_antitone hν (by omega : 3 * R ≤ 3 * N)).trans
    (Lower.axial_le_product hν hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
