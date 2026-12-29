module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Axial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform constants over a mass window

All estimates below concern the actual free state of the chosen row.
The relative-amplitude gain and the strict second-harmonic bound are
used on precisely the same prefix as the ordinary susceptibility.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Threshold
open Thermal.Length Infrared
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {M c η C θ L : ℝ}

/-- One exponent and comparison constant work on every row of the window. -/
theorem rows (hd : Density M c) (hc : 0 < c) (hp : Length.Return.Powers M η C)
    (hη : 0 < η) (hC : 0 < C) (hs : Aperture.Strict M θ L) (hθ : 0 < θ) (hL : 0 < L) :
    ∃ α B : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 1 ≤ B ∧
      ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, (R:ℝ)*m β ≤ M →
        Row (XY.freeState β) α B R := by
  let α := min (1/8) (min η θ)
  let B := max (max (max 1 pointDecayConstant) c⁻¹) (max (pointDecayConstant*C/c) (max C L))
  have ha : 0 < α := lt_min (by norm_num) (lt_min hη hθ)
  have he : α ≤ η := (min_le_right ..).trans (min_le_left ..)
  have ht : α ≤ θ := (min_le_right ..).trans (min_le_right ..)
  have h₀ : max 1 pointDecayConstant ≤ B := (le_max_left ..).trans (le_max_left ..)
  have h₁ : pointDecayConstant ≤ B := (le_max_right ..).trans h₀
  have h₂ : c⁻¹ ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₃ : pointDecayConstant * C / c ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₄ : C ≤ B := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₅ : L ≤ B := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₆ : 1 ≤ B := (le_max_left ..).trans h₀
  refine ⟨α,B,ha,min_le_left ..,h₆,?_⟩
  intro β hb R hR
  have hβ := in_band hb
  have a := Length.Return.Active.of_mem hβ
  have hg := a.axial_pos
  have hw {i : ℕ} (hi : i ≤ R) := window_mono hβ hi hR
  have hv {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : (1:ℝ) ≤ (j:ℝ)/i :=
    (one_le_div (Nat.cast_pos.mpr hi)).mpr (Nat.cast_le.mpr hij)
  refine ⟨a,ha,min_le_left ..,h₆,?_,?_,?_,?_⟩
  · intro i hi hiR
    have hu := Record.Axis.regular_upper a.regular hi
    refine ⟨hu.trans (mul_le_mul_of_nonneg_right h₁ (Ratio.Window.density_pos a hi).le),?_⟩
    exact ((le_inv_mul_iff₀ hc).mpr (hd β hb i hi (hw hiR))).trans
      (mul_le_mul_of_nonneg_right h₂ (hg i).le)
  · intro i j hi hij hj
    have hl := (hp.magnetic hC hd hc hb hi hij (hw hj)).1
    have hP := pointDecayConstant_pos
    refine (Real.rpow_le_rpow_of_exponent_le (hv hi hij) (add_le_add le_rfl he)).trans ?_
    exact ((inv_mul_le_iff₀ (by positivity)).mp hl).trans
      (mul_le_mul_of_nonneg_right h₃ (div_pos (hg _) (hg _)).le)
  · intro i j hi hij hj
    have hu := (hp β hb i j hi hij (hw hj)).2.2.2
    have hx : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
    have hy : 0 < (j:ℝ) := Nat.cast_pos.mpr (hi.trans hij)
    have hz := Ratio.value_pos hβ.1
    refine (Real.rpow_le_rpow_of_exponent_le (hv hi hij)
      (show α ≤ 2*η by linarith only [he,hη])).trans ?_
    change Ratio.value β j / Ratio.value β i ≤ _ at hu
    rw [show (i:ℝ)/j = ((j:ℝ)/i)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),
      ← div_eq_mul_inv,div_le_div_iff₀ (hz i) (by positivity),mul_comm] at hu
    change _ ≤ B * (Ratio.value β i / Ratio.value β j)
    rw [← mul_div_assoc,le_div_iff₀ (hz j)]
    exact hu.trans (mul_le_mul_of_nonneg_right h₄ (hz i).le)
  intro i j hi hij hj
  have hr := Real.rpow_le_rpow_of_exponent_le (hv hi hij) (sub_le_sub_left ht (3/2))
  exact (hs β hb i j hi hij (hw hj)).trans
    (mul_le_mul h₅ hr (Real.rpow_nonneg (zero_le_one.trans (hv hi hij)) _) (hL.le.trans h₅))

/-- In the unit window the ordinary and relative bounds are supplied by
the same bounded-twist data. The remaining input is the strict harmonic. -/
theorem rows_of_twist (ht : Current.BoundedTwist) (hs : Aperture.Strict 1 θ L)
    (hθ : 0 < θ) (hL : 0 < L) :
    ∃ α B : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 1 ≤ B ∧
      ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ R : ℕ, (R:ℝ)*m β ≤ 1 →
        Row (XY.freeState β) α B R := by
  obtain ⟨b⟩ := Aperture.Mark.bounds ht
  exact rows b.density b.hc b.powers b.hη b.hC hs hθ hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
