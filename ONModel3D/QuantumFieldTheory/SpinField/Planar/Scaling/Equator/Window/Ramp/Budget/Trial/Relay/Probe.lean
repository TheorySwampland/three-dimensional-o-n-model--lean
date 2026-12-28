module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first harmonic cannot be too small. Test the actual wired
law against the untruncated trial and use its second moment in the
reference state. This direction requires no two-leg replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior
open NonGaussian (betaChi)
open Plan.Scale

variable {ν μ : State} {D A F : Finset Site} {α C B : ℝ} {o : Site} {l d : ℕ}

private theorem weighted_reading (v : SpinSpace 2) {z : ℝ} (h : |z| ≤ B) :
    128 * (v 0 * z) ≤ B * (‖v‖ ^ 2 + 4096) := by
  have hv : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hz : v 0 * z ≤ ‖v‖ * B := (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul hv h (abs_nonneg _) (norm_nonneg _)))
  have he : 128 * ‖v‖ ≤ ‖v‖ ^ 2 + 4096 := by linarith only [sq_nonneg (‖v‖ - 64)]
  linarith only [hz, mul_le_mul_of_nonneg_left he ((abs_nonneg _).trans h)]

theorem reading_le (hμ : ResamplesWindow betaChi A μ) (hA : A ⊆ D) (hF : F ⊆ A)
    (a : ℝ) (hw : ∀ x, |wire betaChi μ D A x 0| ≤ B) :
    128 * alignedMean betaChi D (reading F a) ≤
      B * ((∫ σ, ‖reading F a σ‖ ^ 2 ∂μ.toMeasure) + 4096) := by
  have hw' := (continuous_wire betaChi μ D A 0).comp (continuous_read A)
  have hu : Continuous fun σ => reading F a σ 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_reading F a)
  have hi : Integrable (fun σ => ‖reading F a σ‖ ^ 2) μ.toMeasure :=
    ((continuous_reading F a).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => reading F a σ 0 * wire betaChi μ D A (read A σ) 0) μ.toMeasure :=
    (hu.mul hw').integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_mono (hj.const_mul 128) ((hi.add (integrable_const 4096)).const_mul B)
    (fun σ => weighted_reading (reading F a σ) (hw (read A σ)))
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_const_mul, integral_add hi (integrable_const _),
    integral_const, probReal_univ, one_smul] at he
  erw [reading_matrix hμ hA hF a 0 0, ite_eq_left rfl] at he
  exact he

theorem probe_lower (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (move o (box d))) (hB : 0 ≤ B)
    (hw : ∀ y, |wire betaChi μ (move o (box d)) (move o (box l)) y 0| ≤ B) :
    leg ν d / leg ν l ≤ 4096 * C ^ 2 * B := by
  have hL := leg_pos a.free l
  have hC := a.constant_pos
  have hA := cube_inside o hd
  have hF := offset_subset o l
  have h := reading_le (hμ.inside _ hA).window hA hF (1 / leg ν l) hw
  have hM := trial_square a hl (hμ.pair _ (hF.trans hA)) 1
  have hm := aligned_lower a.free o (hl.trans hd) (hF.trans hA) (offset_nonempty _ _)
    (by positivity : 0 ≤ 1 / leg ν l)
  change 1 / leg ν l * (leg ν (8 * d) / 2) ≤ _ at hm
  have ht : 128 * (1 / leg ν l * (leg ν (8 * d) / 2)) ≤ B * (8192 * C) := by
    refine ((mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 128)).trans h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hM, a.constant]) hB
  calc
    _ ≤ 32 * C * leg ν (8 * d) / leg ν l := div_le_div_of_nonneg_right
      (eight_leg a (hl.trans hd)) hL.le
    _ = C / 2 * (128 * (1 / leg ν l * (leg ν (8 * d) / 2))) := by ring
    _ ≤ C / 2 * (B * (8192 * C)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem first_lower (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d)
    (hμ : FreeReference ν μ (move o (box d)))
    (ht : harmonic betaChi μ (move o (box d)) (move o (box l)) 1 ≤ 1 / 8) :
    leg ν d / leg ν l ≤
      16384 * C ^ 2 * harmonic betaChi μ (move o (box d)) (move o (box l)) 1 := by
  have hh := cube_inside o hd
  have hn := Angle.harmonic_nonneg NonGaussian.Threshold.betaChi_pos.le μ hh 1
  exact (probe_lower a hl hd hμ (by positivity) (fun y => hμ.wire_le hh ht y 0)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
