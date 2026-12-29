module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper box estimate bounds the coefficients of small lattice
averages throughout the closed screening annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Stress (position)
open Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Gap.Screen.Transport (region)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {ε : ℝ}

theorem average_uniform (hν : IsFreeBoundaryState betaChi ν)
    (hu : ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℕ in atTop,
      (z (mesh r)).val^2 * boxSum ν r ≤ L*(r:ℝ)^3) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ x : Point 2, x ∈ region →
      ∃ D : Finset Site, D ⊆ shell r ∧ 0 < D.card ∧
        (z (mesh r)).val / (D.card : ℝ) ≤ C / Report.unit ν r ∧
        ∀ y ∈ D, dist (position (mesh r) y) x ≤ ε := by
  let δ := min 1 (ε/5)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,hb⟩ := hu
  refine ⟨Real.sqrt L / δ^3,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0,mesh_vanishing.eventually_le_const hd]
    with r hB hr hm x hx
  obtain ⟨D,hD,hc,hxD⟩ := Stress.Fixed.Gap.Screen.Transport.average_sites hd
    (min_le_left _ _) hr hm x hx
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hdc : 0 < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hc
  refine ⟨D,hD,Nat.cast_pos.mp hdc,?_,fun y hy => (hxD y hy).trans ?_⟩
  · rw [div_le_div_iff₀ hdc (Report.unit_pos hν hr)]
    calc
      _ ≤ Real.sqrt L * (r:ℝ)^3 := by
        have hsum := Threshold.boxSum_pos hν r
        apply le_of_sq_le_sq _ (by positivity)
        rw [Report.unit,mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hL.le]
        convert mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (r:ℝ)^3) using 1 <;> ring
      _ = Real.sqrt L / δ^3 * (δ*(r:ℝ))^3 := by rw [mul_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith only [show δ ≤ ε/5 from min_le_right _ _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
