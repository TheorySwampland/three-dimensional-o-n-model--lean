module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Unconditional finite-scale bounds before the curvature improvement
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

theorem Pin.raw (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) :
    Pin Λ S d (∑ e ∈ S, betaChi * d e ^ 2) := by
  have he := basic (XY.bondCharge Λ) (fun _ => NonGaussian.Threshold.betaChi_pos.le)
    (XY.cut S d Λ)
  have eq : ∑ e, betaChi * XY.cut S d Λ e ^ 2 = ∑ e ∈ S, betaChi * d e ^ 2 := by
    rw [← XY.sum_cut hS (fun e => betaChi * d e ^ 2)]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.val ∈ S <;> simp [XY.cut, h]
  rw [eq] at he
  exact he

theorem raw_bound {r : ℕ} (hr : 0 < r) (i : Fin 3) :
    (∑ e ∈ bonds r i, betaChi * direction r i e ^ 2) ≤ 4500 * betaChi * r := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hb := NonGaussian.Threshold.betaChi_pos
  rw [bonds, Finset.sum_image (by
    intro x _ y _ h
    exact congrArg Prod.fst h)]
  calc
    _ ≤ ∑ _ ∈ box (2*r), betaChi * (6 / (r:ℝ))^2 := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hb.le
      simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) (coeff_bound hr i x) 2
    _ = (2 * (2 * (r:ℝ)) + 1)^3 * (betaChi * (6 / (r:ℝ))^2) := by
      rw [Finset.sum_const, PhaseDiagram.Pressure.box_card, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ (5*(r:ℝ))^3 * (betaChi * (6 / (r:ℝ))^2) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      linarith only [show (1:ℝ) ≤ r by exact_mod_cast hr]
    _ = _ := by field_simp; ring

theorem raw_pin {r : ℕ} (hr : 0 < r) (i : Fin 3) :
    Pin (box (6*r-1)) (bonds r i) (direction r i) (4500 * betaChi * r) :=
  Energy.mono (Pin.raw (bonds_incident r i) _) (raw_bound hr i)

theorem raw_fourth {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 0 < r) (i : Fin 3) :
    (∫ σ, |gibbsAverage (box (6*r-1)) (J r i) σ|^4 ∂ν.toMeasure) ≤
      24 * Real.exp (1/2) * (4500 * betaChi * r)^2 := by
  have hb := NonGaussian.Threshold.betaChi_pos
  exact fourth hν (by positivity) (raw_pin hr i)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
