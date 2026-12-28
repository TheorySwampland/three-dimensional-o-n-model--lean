module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Harmonic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Prefix.Power
import Mathlib.Tactic.Linarith

/-! Restrict the thermal ratio theorem to the free susceptibility
threshold, where the mass cutoff is absent. The separate upper bound
for the second harmonic uses its own box history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter StatisticalMechanics
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian Threshold Qualification
open Thermal (m_betaChi)
open Thermal.Length (data_of_prefix)

variable {ν : State} {δ A : ℝ}

private theorem magnetic_growth (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ η B : ℝ, 0 < η ∧ 1 ≤ B ∧
      (∀ r : ℕ, 1 ≤ r → axial ν r ≤ B * boxDensity ν r ∧ boxDensity ν r ≤ B * axial ν r) ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        ((R:ℝ)/r)^(1+η) ≤ B * (axial ν r / axial ν R) ∧
        ((R:ℝ)/r)^(2*η) ≤ B * (relative ν r / relative ν R) := by
  obtain ⟨l,hl,K,W,hK,hW,h⟩ := Thermal.Length.Remote.peaks ht
  obtain ⟨⟨hw⟩,_,_,η,C,hη,_,hC,hp⟩ :=
    data_of_prefix ht (h.ends (by omega)) hK.le hW (h.sources 1) hl
  obtain ⟨c,hc,hd⟩ := hw.density 1
  rw [free_unique hν free_at_chi]
  let B := max (max pointDecayConstant c⁻¹) (max (pointDecayConstant * C / c) C)
  have h₁ : pointDecayConstant ≤ B := (le_max_left ..).trans (le_max_left ..)
  have h₂ : c⁻¹ ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₃ : pointDecayConstant * C / c ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₄ : C ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hβ : betaChi ∈ Set.Icc (betaChi/2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  have hm (R : ℕ) : (R:ℝ) * Thermal.m betaChi ≤ 1 := by rw [m_betaChi,mul_zero]; norm_num
  have hC' := zero_lt_one.trans_le hC
  have ha := axial_pos free_at_chi
  refine ⟨η,B,hη,hC.trans h₄,fun r hr => ?_,fun r R hr hR => ?_⟩
  · have hu := axial_upper free_at_chi hr
    rw [mul_div_assoc] at hu
    refine ⟨hu.trans (mul_le_mul_of_nonneg_right h₁ (boxDensity_pos free_at_chi hr).le),?_⟩
    exact ((le_inv_mul_iff₀ hc).mpr (hd _ hβ _ hr (hm r))).trans
      (mul_le_mul_of_nonneg_right h₂ (ha r).le)
  · have hP := pointDecayConstant_pos
    have hl := (hp.magnetic hC' hd hc hβ hr hR (hm R)).1
    have hu := (hp _ hβ _ _ hr hR (hm R)).2.2.2
    have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
    refine ⟨((inv_mul_le_iff₀ (by positivity)).mp hl).trans
      (mul_le_mul_of_nonneg_right h₃ (div_pos (ha _) (ha _)).le),?_⟩
    change relative (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi) R / relative (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi) r ≤ _ at hu
    have hb := relative_pos free_at_chi
    rw [show (r:ℝ)/R = ((R:ℝ)/r)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← div_eq_mul_inv,div_le_div_iff₀ (hb r) (by positivity),mul_comm] at hu
    rw [← mul_div_assoc,le_div_iff₀ (hb R)]
    exact hu.trans (mul_le_mul_of_nonneg_right h₄ (hb r).le)

/-- One dyadic history for the actual second harmonic suffices in
addition to the standard twist bound. No continuum field is used. -/
theorem growth (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hδ : 0 < δ) (hA : 1 ≤ A) (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ α C : ℝ, Growth ν α C := by
  obtain ⟨η,B,hη,hB,hd,hb⟩ := magnetic_growth hν ht
  obtain ⟨L,hL,hu⟩ := Record.Axis.harmonic_history hν hδ
    (show 1 ≤ 1001*A by linarith only [hA])
  let α := min (1/8) (min η (δ/2))
  have ha : 0 < α := lt_min (by norm_num) (lt_min hη (half_pos hδ))
  have he : α ≤ η := (min_le_right ..).trans (min_le_left ..)
  have hf : α ≤ δ/2 := (min_le_right ..).trans (min_le_right ..)
  have hC : B ≤ max B L := le_max_left ..
  refine ⟨α,max B L,⟨hν,ha,min_le_left ..,hB.trans hC,fun r hr => ?_,
    fun r R hr hR => ?_,fun r R hr hR => ?_,fun r R hr hR => ?_⟩⟩
  · exact ⟨(hd r hr).1.trans (mul_le_mul_of_nonneg_right hC (boxDensity_pos hν hr).le),
      (hd r hr).2.trans (mul_le_mul_of_nonneg_right hC (axial_pos hν r).le)⟩
  · have hh := (one_le_div (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mpr (Nat.cast_le.mpr hR)
    exact (Real.rpow_le_rpow_of_exponent_le hh (add_le_add le_rfl he)).trans
      (((hb r R hr hR).1).trans (mul_le_mul_of_nonneg_right hC
        (div_pos (axial_pos hν _) (axial_pos hν _)).le))
  · have hh := (one_le_div (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mpr (Nat.cast_le.mpr hR)
    exact (Real.rpow_le_rpow_of_exponent_le hh (show α ≤ 2*η by linarith only [he,hη])).trans
      (((hb r R hr hR).2).trans (mul_le_mul_of_nonneg_right hC
        (div_pos (relative_pos hν _) (relative_pos hν _)).le))
  · have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have hz := (one_le_div hx).mpr (Nat.cast_le.mpr hR)
    have hr' := hu R (Record.Axis.charge_all hν hδ hA hy R) r hr hR
    rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div] at hr'
    refine ((div_le_iff₀ (amplitude_pos hν _)).mpr hr').trans ?_
    exact mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le hz
      (by linarith only [hf])) (by positivity) (hL.le.trans (le_max_right ..))

theorem growth_of_axis (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {a : ℝ} (ha : 0 < a) (hc : ∀ᶠ j : ℕ in atTop,
      a * Charge.mass ν (2^j) ≤ ((2:ℝ)^j)^3 * Charge.axial ν (2^j)) :
    ∃ α C : ℝ, Growth ν α C := by
  obtain ⟨δ,A,hδ,hA,hy⟩ := Record.Axis.charge_records hν ha hc
  exact growth hν ht hδ hA hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
