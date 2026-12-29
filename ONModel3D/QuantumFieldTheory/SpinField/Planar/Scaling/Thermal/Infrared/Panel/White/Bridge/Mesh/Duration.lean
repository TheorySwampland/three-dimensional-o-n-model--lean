module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round the host radius down to a dyadic index. The last half
scale uses the axial propagation bound at that index, so the hypothesis
on the row ends exactly at the host radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open StatisticalMechanics.PhaseDiagram
open Length (in_band)
open NonGaussian.Relative (duration duration_eq)
open Equator.Window.Bridge.Mesh (unit)

theorem duration_bound (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : Length.Band) (i R : ℕ), 2 ≤ R → 2^i ≤ R → (R:ℝ)*m β ≤ 1 →
      duration (XY.freeState β) (11/4) i ≤ D * unit (XY.freeState β) R := by
  obtain ⟨C,hC,h⟩ := width_bound ht
  obtain ⟨c,hc,he⟩ := Length.Return.Patch.amplitude_multiple (11/4) hC 2
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C*c⁻¹,by positivity,fun β i R hr hi hR => ?_⟩
  have hn := Length.Return.Active.band β
  let j := Nat.log 2 R
  have h₁ : 1 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hr
  have hij : i ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hi
  have hl : 2^j ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hu : R ≤ 2*2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have hm := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (m_nonneg (in_band β.property))).trans hR
  rw [Nat.cast_pow,Nat.cast_two] at hm
  obtain ⟨hw,hw'⟩ := h β j hm
  have ha := (le_inv_mul_iff₀ hc).mpr ((he hn j h₁ hw).trans (hn.amplitude_antitone hu))
  have hi' : duration (XY.freeState β) (11/4) i ≤ duration (XY.freeState β) (11/4) j := by
    rw [duration_eq,duration_eq]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ (by norm_num) hij) (by norm_num))
      (NonGaussian.NearLeg.budget_mono _ _ hij) (Length.Ratio.Window.budget_pos hn _ _).le
      (by positivity)
  have ht' : (2:ℝ)^j ≤ R := by exact_mod_cast hl
  exact hi'.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) ht' 3)
    (hw'.trans (mul_le_mul_of_nonneg_left ha hC'.le)) (hn.width_pos _ _).le
    (by positivity)).trans_eq (by unfold unit; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
