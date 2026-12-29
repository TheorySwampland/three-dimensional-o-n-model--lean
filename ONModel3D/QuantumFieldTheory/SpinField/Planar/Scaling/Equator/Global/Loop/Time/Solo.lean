module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Unit

/-! # Angular transport with a uniform remainder

The unit-arm estimate is used only in this final step.
At every positive aperture the driver and angular rate are the two
actual derivatives given by the time potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64) :
    ∃ δ C K : ℝ, 0 < δ ∧ δ < 1/16 ∧ 0 < C ∧ 0 < K ∧
      ∀ p ∈ Ioc 0 (1/12:ℝ), ∀ x t : ℝ, exp x ≤ δ →
        π * (smooth α (signal (entropy ν) (mask C p (exp x))) t -
          smooth α (pairLog (entropy ν)) t) +
          π * smooth α (fun u => mix p (fun b => work (entropy ν) b u) x) t +
          p * smooth α (signal (entropy ν) (cap p (exp x))) t -
          K * (exp x)^(1/8:ℝ) ≤
        smooth α (driver (entropy ν) p x) t -
          1/128 * smooth α (fun u => angleRate (entropy ν) p (u,x)) t := by
  obtain ⟨δ,C,K,hδ,hδ',hC,hK,h⟩ := estimate hν ha hu
  obtain ⟨B,hB,hb⟩ := Contact.unit hν
  refine ⟨δ,C,K*(1+B)+1,hδ,hδ',hC,by positivity,?_⟩
  intro p hp x t hx
  refine (sub_le_sub le_rfl ?_).trans (h p hp x t hx)
  have he : 0 ≤ (exp x)^(1/8:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Prefix.smooth_bound_of hν ha hb t)) (mul_nonneg hK he)).trans ?_
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
