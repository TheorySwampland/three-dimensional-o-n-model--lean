module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Bottom

/-! At the last dyadic shell the physical stencil radius and the shell size
are comparable. A common schedule still allows distinct reference widths
in the two cubic types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open Calibration

variable {L ζ : ℝ} {j k : ℕ} {w : Width}

/-- Ratio bound independent of the width and mesh. -/
def baseRatio (D : Calibration) : ℕ := tensorRadius D 0 (fun _ => .reference)

theorem baseRatio_pos (D : Calibration) : 0 < baseRatio D :=
  tensorRadius_pos _ _ _

theorem common_radius_bound (D : Calibration) (k : ℕ) (w : Width) (c : Part) :
    tensorRadius D k (fun _ => w) ≤ baseRatio D * (widthRadius D k c w).val := by
  cases w with
  | reference => exact Nat.le_mul_of_pos_right _ (D.base c).pos
  | growing m | calibrated m =>
    simp only [tensorRadius, widthRadius, max_self]
    exact Nat.le_mul_of_pos_left _ (baseRatio_pos D)

theorem layer_width_le (hL : 1 ≤ L)
    (hj : stopRadius L b D k W ≤ shellSize j) (c : Part) :
    b.val * (widthRadius D k c (W c)).val ≤ shellSize j := by
  have hw := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (widthRadius_le_tensorRadius D k W c)) b.property.le
  exact hw.trans ((le_mul_of_one_le_left
    (mul_nonneg b.property.le (Nat.cast_nonneg _)) hL).trans hj)

theorem layer_mesh_le (hL : 1 ≤ L) (hj : stopRadius L b D k W ≤ shellSize j) :
    b.val ≤ shellSize j := by
  have hr : (1 : ℝ) ≤ tensorRadius D k W := by exact_mod_cast tensorRadius_pos _ _ _
  exact (le_mul_of_one_le_right b.property.le hr).trans
    ((le_mul_of_one_le_left (mul_nonneg b.property.le (Nat.cast_nonneg _)) hL).trans hj)

/-- The comparison with either width works even when the selected
reference radii are unequal. -/
theorem layer_width_lower (hL : 0 < L)
    (hj : AtLayer (stopRadius L b D k (fun _ => w)) j true) (c : Part) :
    (2 * L * baseRatio D)⁻¹ * shellSize j ≤ b.val * (widthRadius D k c w).val := by
  have ht : shellSize (j+1) < L * (b.val * (tensorRadius D k (fun _ => w) : ℝ)) := hj.2
  rw [shellSize_succ] at ht
  have hb : 0 < (baseRatio D : ℝ) := Nat.cast_pos.mpr (baseRatio_pos D)
  have h := Nat.cast_le (α := ℝ) |>.mpr (common_radius_bound D k w c)
  rw [Nat.cast_mul] at h
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [ht, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h b.property.le) hL.le]

/-- Full coefficient of the unscaled pair expansion. -/
def bondFactor (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (c : Part) (w : Width) : ℝ :=
  let R := widthRadius D k c w
  multiplier D b c * widthFactor Δ B z D k c w * D.factor c R.val * (R.val : ℝ)⁻¹ ^ 3

theorem bondFactor_bound (hD : Calibrated ν Δ B z D) (ha : Vanishing a) (hζ : 0 < ζ)
    (hL : 1 ≤ L) (c : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j true →
        |bondFactor Δ B z D (a k) k c w| ≤ C * shellSize j ^ (-3 - ζ) := by
  obtain ⟨C, hC, hc⟩ := hD.width_scale_bound c ha hζ
  have hb : 0 < (baseRatio D : ℝ) := Nat.cast_pos.mpr (baseRatio_pos D)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨C * ((2 * L * baseRatio D)⁻¹) ^ (-3 - ζ), by positivity, ?_⟩
  filter_upwards [hc] with k hk j w hj
  refine (hk w ((layer_width_le hL hj.1 c).trans (shellSize_le_one j))).trans ?_
  have hu := shellSize_pos j
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity) (layer_width_lower hL' hj c)
    (by linarith : -3 - ζ ≤ 0)
  rw [Real.mul_rpow (by positivity) hu.le] at hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hC.le

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
