module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The ordinary lower growth bound controls both normalizations of
a window at the free critical point, uniformly in its location. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window

open NonGaussian Threshold StatisticalMechanics.PhaseDiagram Scaling.Record
open Critical (pointDecayConstant pointDecayConstant_pos)
local notation "ν" => XY.freeState betaChi

variable {p A : ℝ} (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)

include hp hA hg in
theorem density :
    ∃ C ≥ (1:ℝ), ∀ j : ℕ, boxSum ν (2*2^j) ≤ C * ((box (2^j)).card:ℝ) * axial ν (2^j) := by
  obtain ⟨c,hc,h⟩ := Axis.density_lower free_at_chi (by linarith only [hp] : 1 ≤ p) hA hg 1
  refine ⟨max 1 (8/c),le_max_left ..,fun j => ?_⟩
  have hr : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hh := h (2*2^j) (by omega)
  rw [one_mul,boxDensity,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have ha := axial_pos free_at_chi (2^j)
  have hb : ((2^j:ℕ):ℝ)^3 ≤ (box (2^j)).card := by exact_mod_cast Contact.cube_lower (2^j)
  calc
    _ ≤ (axial ν (2 * 2^j) * ((2 * 2^j:ℕ):ℝ)^3) / c := (le_div_iff₀' hc).mpr hh
    _ = (8/c) * ((2^j:ℕ):ℝ)^3 * axial ν (2*2^j) := by push_cast; ring
    _ ≤ _ := mul_le_mul (mul_le_mul (le_max_right ..) hb (by positivity) (by positivity))
      (axial_antitone free_at_chi (by omega)) (axial_pos free_at_chi _).le (by positivity)

include hp hA hg in
theorem shift (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ j : ℕ, axial ν (2^j) ≤ C * axial ν (2^(j+d)) := by
  obtain ⟨c,hc,h⟩ := Axis.density_lower free_at_chi (by linarith only [hp] : 1 ≤ p) hA hg (2^d)
  refine ⟨max 1 (pointDecayConstant/c),le_max_left ..,fun j => ?_⟩
  have hr : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hh := h (2^j) hr
  rw [← pow_add,add_comm d j] at hh
  refine (Axis.regular_upper (Qualification.regular free_at_chi) hr).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (axial_pos free_at_chi _).le)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hh) pointDecayConstant_pos.le

include hp hA hg in
theorem past (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ j ≥ d, axial ν (2^(j-d)) ≤ C * axial ν (2^j) := by
  obtain ⟨C,hC,h⟩ := shift hp hA hg d
  exact ⟨C,hC,fun j hj => by simpa only [Nat.sub_add_cancel hj] using h (j-d)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window
