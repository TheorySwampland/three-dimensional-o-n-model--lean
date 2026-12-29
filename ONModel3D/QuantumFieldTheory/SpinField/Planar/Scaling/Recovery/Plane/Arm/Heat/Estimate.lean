module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import Mathlib.Tactic.Ring

/-! Uniform prediction towards a box by a finite magnetic record
controls the reverse prediction of any bounded reading of that box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat

open Critical Filter MeasureTheory StatisticalMechanics
open Recovery.Cell (information information_le information_eq read mean residual_eq
  measurable_residual abs_residual centered integrable_row)
open Recovery.Block.Refresh (clip clip_ae clip_bound measurable_clip)
open Recovery.Relay.Label (integral_mul_condExp)
open Recovery.Separation.Transfer (product_bound)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A B : Set Site} {F : Ω → Field 2}
    {c : ℕ → Cut} {j : ℕ} {d : ℝ}

/-- Reversing a finite-record predictor costs at most twice the square
root of the forward squared error for unit-interval readings. -/
theorem reverse_error (hF : Measurable F)
    (hc : Measurable[information A] (read c j ∘ F))
    (hP : ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
      DependsOn Y B →
      (∫ σ, ((ν.toMeasure[Y | information A]) σ - mean ν c j F Y (read c j (F σ)))^2
        ∂ν.toMeasure) < d)
    {X : Ω → ℝ} (hX : Measurable[information A] X) (hXb : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    (∫ σ, (ν.toMeasure[Recovery.residual ν c j F X | information B] σ)^2 ∂ν.toMeasure) ≤
      2 * Real.sqrt d := by
  let μ := ν.toMeasure
  let R := Recovery.residual ν c j F X
  let q := μ[R | information B]
  let Y (σ : Ω) := (clip (q σ) + 1) / 2
  have hXm := hX.mono (information_le A) le_rfl
  have hRm : Measurable R := measurable_residual ν c j hF hXm
  have hRb : ∀ σ, |R σ| ≤ 1 := abs_residual ν c j F hXb
  have hR : MemLp R 2 μ := MemLp.of_bound hRm.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hRb σ))
  have hq : MemLp q 2 μ := hR.condExp one_le_two
  have hqm : Measurable[information B] q := stronglyMeasurable_condExp.measurable
  have hYm : Measurable[information B] Y :=
    ((measurable_clip.comp hqm).add_const 1).div_const 2
  have hYb (σ : Ω) : Y σ ∈ Set.Icc (0:ℝ) 1 := by
    have h := abs_le.mp (clip_bound (q σ))
    change 0 ≤ (clip (q σ) + 1)/2 ∧ (clip (q σ) + 1)/2 ≤ 1
    constructor <;> linarith [h.1,h.2]
  have hYD : DependsOn Y B := by
    rw [information_eq] at hYm
    exact StatisticalMechanics.CenterPlane.dependsOn_of_observed hYm
  have hYa := hYm.mono (information_le B) le_rfl
  have hY : MemLp Y 2 μ := MemLp.of_bound hYa.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_of_nonneg (hYb σ).1).trans_le (hYb σ).2)
  have hclip : (fun σ => 2 * Y σ - 1) =ᵐ[μ] q := by
    filter_upwards [clip_ae (information_le B) hRm hRb] with σ hσ
    change clip (q σ) = q σ at hσ
    dsimp [Y]
    rw [hσ]
    ring
  have hz : (∫ σ, R σ ∂μ) = 0 := centered ν c j hF hXm hXb
  have henergy : (∫ σ, (q σ)^2 ∂μ) = 2 * (∫ σ, R σ * Y σ ∂μ) := by
    calc
      _ = ∫ σ, q σ * q σ ∂μ := integral_congr_ae (.of_forall fun _ => by ring)
      _ = ∫ σ, R σ * q σ ∂μ :=
        (integral_mul_condExp (information_le B) (hR.integrable one_le_two)
          hqm (hR.integrable_mul hq)).symm
      _ = ∫ σ, 2 * (R σ * Y σ) - R σ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hclip] with σ hσ
        rw [← hσ]
        ring
      _ = _ := by
        have hi : Integrable (fun σ => 2 * (R σ * Y σ)) μ := (hR.integrable_mul hY).const_mul _
        rw [integral_sub hi (hR.integrable one_le_two),integral_const_mul,hz,sub_zero]
  let Z (σ : Ω) := mean ν c j F Y (read c j (F σ))
  have hZ : MemLp Z 2 μ := MemLp.of_bound
    ((Cell.measurable_row c j hF _).aestronglyMeasurable) 1
    (.of_forall fun σ => by
      have h := Cell.mean_mem ν c j F hYb (read c j (F σ))
      exact (Real.norm_of_nonneg h.1).trans_le h.2)
  let P := μ[Y | information A]
  have hPa : MemLp P 2 μ := hY.condExp one_le_two
  have hRA : Measurable[information A] R := by
    have hzA : Measurable[information A]
        (fun σ => mean ν c j F X (read c j (F σ))) :=
      (measurable_of_finite (mean ν c j F X)).comp hc
    convert hX.sub hzA using 1
    exact funext (residual_eq ν c j F X)
  have hpair : (∫ σ, R σ * Y σ ∂μ) = ∫ σ, R σ * (P σ - Z σ) ∂μ := by
    calc
      _ = ∫ σ, R σ * P σ ∂μ := by
        simp only [mul_comm (R _)]
        exact integral_mul_condExp (information_le A) (hY.integrable one_le_two)
          hRA (hY.integrable_mul hR)
      _ = _ := by
        simp only [mul_sub]
        have hi : Integrable (fun σ => R σ * P σ) μ := hR.integrable_mul hPa
        have hj : Integrable (fun σ => R σ * Z σ) μ := hR.integrable_mul hZ
        rw [integral_sub hi hj]
        rw [show (∫ σ, R σ * Z σ ∂μ) = 0 from Cell.integral_mul ν c j hF hXm hXb (mean ν c j F Y),sub_zero]
  have hr : (∫ σ, (R σ)^2 ∂μ) ≤ 1 := by
    refine (integral_mono hR.integrable_sq (integrable_const 1) fun σ => ?_).trans_eq (by simp [μ])
    simpa only [one_pow,abs_one] using (sq_le_sq.mpr (by simpa only [abs_one] using hRb σ) :
      (R σ)^2 ≤ (1:ℝ)^2)
  have hp : (∫ σ, (P σ - Z σ)^2 ∂μ) < d := hP Y hYa hYb hYD
  rw [henergy,hpair]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  calc
    _ ≤ ∫ σ, |R σ * (P σ - Z σ)| ∂μ :=
      (le_abs_self _).trans (abs_integral_le_integral_abs)
    _ ≤ Real.sqrt (∫ σ, (R σ)^2 ∂μ) * Real.sqrt (∫ σ, (P σ - Z σ)^2 ∂μ) :=
      product_bound hR (hPa.sub hZ)
    _ ≤ _ := by
      have h := mul_le_mul (Real.sqrt_le_sqrt hr) (Real.sqrt_le_sqrt hp.le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg 1)
      simpa only [Real.sqrt_one,one_mul] using h


/-- The signed finite record average has the same bound as the original reading. -/
def coefficient (ν : ProbabilityMeasure Ω) (c : ℕ → Cut) (j : ℕ)
    (F : Ω → Field 2) (X : Ω → ℝ) (k : Recovery.Cell.Row j) : ℝ :=
  2 * mean ν c j F (fun σ => (X σ + 1)/2) k - 1

private theorem unit_positive {X : Ω → ℝ} (hX : ∀ σ, |X σ| ≤ 1) (σ : Ω) :
    (X σ + 1)/2 ∈ Set.Icc (0:ℝ) 1 := by
  have hx := abs_le.mp (hX σ)
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem coefficient_bound {X : Ω → ℝ} (hb : ∀ σ, |X σ| ≤ 1) (k : Recovery.Cell.Row j) :
    |coefficient ν c j F X k| ≤ 1 := by
  have h := Recovery.Cell.mean_mem ν c j F (unit_positive hb) k
  unfold coefficient
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- The same comparison for signed readings, using a bounded affine
rescaling of the explicit averages on the finite record. -/
theorem signed_error (hF : Measurable F)
    (hc : Measurable[information A] (read c j ∘ F))
    (hP : ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
      DependsOn Y B →
      (∫ σ, ((ν.toMeasure[Y | information A]) σ - mean ν c j F Y (read c j (F σ)))^2
        ∂ν.toMeasure) < d)
    {X : Ω → ℝ} (hX : Measurable[information A] X) (hXb : ∀ σ, |X σ| ≤ 1) :
    let Z := coefficient ν c j F X ∘ (read c j ∘ F)
    (∫ σ, ((ν.toMeasure[X | information B]) σ - (ν.toMeasure[Z | information B]) σ)^2
      ∂ν.toMeasure) ≤ 8 * Real.sqrt d := by
  intro Z
  let μ := ν.toMeasure
  let X₀ (σ : Ω) := (X σ + 1)/2
  let R := Recovery.residual ν c j F X₀
  have hX₀ : Measurable[information A] X₀ := (hX.add_const 1).div_const 2
  have hR := reverse_error hF hc hP hX₀ (unit_positive hXb)
  have hZ : Measurable Z := (measurable_of_finite (coefficient ν c j F X)).comp
    (hc.mono (information_le A) le_rfl)
  have hi : Integrable X μ :=
    Recovery.Relay.Label.integrable_bound (hX.mono (information_le A) le_rfl)
      (.of_forall hXb)
  have hz : Integrable Z μ := Recovery.Relay.Label.integrable_bound hZ
    (.of_forall fun _ => coefficient_bound hXb _)
  have he : X - Z = (2:ℝ) • R := by
    funext σ
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Z,Function.comp_apply,coefficient,
      R,residual_eq,X₀]
    ring
  have hEq := (condExp_sub hi hz (information B)).symm.trans
    ((condExp_congr_ae (EventuallyEq.of_eq he)).trans (condExp_smul (2:ℝ) R (information B)))
  calc
    _ = ∫ σ, 4 * (μ[R | information B] σ)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hEq] with σ hσ
      change μ[X | information B] σ - μ[Z | information B] σ = 2 * μ[R | information B] σ at hσ
      rw [hσ]
      ring
    _ = 4 * (∫ σ, (μ[R | information B] σ)^2 ∂μ) := integral_const_mul ..
    _ ≤ _ := by linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat
end
