module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! Square-root loss controls a weighted test even when the test
has only an integrated second-moment bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory
open Equator.Window.Ramp.Budget.Trial.Relay (loss)
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

private theorem int {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem loss_test_sq {k r f : X → ℝ} (hk : Continuous k) (hr : Continuous r)
    (hf : Continuous f) (hK : ∀ x, 0 ≤ k x) (hR : ∀ x, 0 ≤ r x)
    (hcap : ∀ x, r x ≤ 2) :
    |(∫ x, f x * k x ∂μ) - ∫ x, f x * r x ∂μ| ^ 2 ≤
      loss μ k r * (2 * (∫ x, (f x)^2 * k x ∂μ) + 4 * (∫ x, (f x)^2 ∂μ)) := by
  let d (x : X) := Real.sqrt (k x) - Real.sqrt (r x)
  let u (x : X) := f x * (Real.sqrt (k x) + Real.sqrt (r x))
  have hd : Continuous d := hk.sqrt.sub hr.sqrt
  have hu : Continuous u := hf.mul (hk.sqrt.add hr.sqrt)
  have hm : (∫ x, (u x)^2 ∂μ) ≤
      2 * (∫ x, (f x)^2 * k x ∂μ) + 4 * (∫ x, (f x)^2 ∂μ) := by
    have h₂ : Integrable (fun x => 2 * ((f x)^2 * k x)) μ :=
      int (((hf.pow 2).mul hk).const_mul 2)
    have h₄ : Integrable (fun x => 4 * (f x)^2) μ := int ((hf.pow 2).const_mul 4)
    calc
      _ ≤ ∫ x, 2 * ((f x)^2 * k x) + 4 * (f x)^2 ∂μ := by
        refine integral_mono (int (hu.pow 2)) (h₂.add h₄) fun x => ?_
        have hs : (Real.sqrt (k x) + Real.sqrt (r x)) ^ 2 ≤ 2 * k x + 4 := by
          nlinarith only [sq_nonneg (Real.sqrt (k x) - Real.sqrt (r x)),
            Real.sq_sqrt (hK x), Real.sq_sqrt (hR x), hcap x]
        calc
          _ = (f x)^2 * (Real.sqrt (k x) + Real.sqrt (r x))^2 := mul_pow _ _ _
          _ ≤ (f x)^2 * (2 * k x + 4) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
          _ = _ := by ring
      _ = _ := by rw [integral_add h₂ h₄, integral_const_mul, integral_const_mul]
  have e : (fun x => f x * k x - f x * r x) = fun x => d x * u x := by
    funext x
    dsimp only [d, u]
    rw [show ∀ a b c : ℝ, (a - b) * (c * (a + b)) = c * a ^ 2 - c * b ^ 2 by
      intros
      ring, Real.sq_sqrt (hK x), Real.sq_sqrt (hR x)]
  have hl : 0 ≤ loss μ k r := integral_nonneg fun _ => sq_nonneg _
  have hfk : Integrable (fun x => f x * k x) μ := int (hf.mul hk)
  have hfr : Integrable (fun x => f x * r x) μ := int (hf.mul hr)
  rw [← integral_sub hfk hfr, e]
  calc
    _ ≤ (Real.sqrt (∫ x, (d x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ))^2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_integral_mul_le_sqrt (int (hd.pow 2)) (int (hu.pow 2))) 2
    _ = loss μ k r * (∫ x, (u x)^2 ∂μ) := by
      have hdl : 0 ≤ ∫ x, (d x)^2 ∂μ := hl
      rw [mul_pow, Real.sq_sqrt hdl, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hl

theorem integral_abs_le_root {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {f g b : Z → ℝ} {L B : ℝ} (hf : Continuous f) (hg : Continuous g) (hb : Continuous b)
    (h : ∀ z, |f z|^2 ≤ b z * (2 * g z + 4 * L^2))
    (hb₀ : ∀ z, 0 ≤ b z) (hg₀ : ∀ z, 0 ≤ g z) (hL : 0 ≤ L)
    (hgL : (∫ z, g z ∂ν) ≤ L^2) (hbB : (∫ z, b z ∂ν) ≤ B) :
    (∫ z, |f z| ∂ν) ≤ 3 * Real.sqrt B * L := by
  let q (z : Z) := 2 * g z + 4 * L^2
  have hq : Continuous q := (hg.const_mul 2).add continuous_const
  have hq₀ (z : Z) : 0 ≤ q z :=
    add_nonneg (mul_nonneg (by norm_num) (hg₀ z)) (by positivity)
  have hpoint (z : Z) : |f z| ≤ Real.sqrt (b z) * Real.sqrt (q z) :=
    (Real.le_sqrt_of_sq_le (h z)).trans_eq (Real.sqrt_mul (hb₀ z) _)
  have hqL : (∫ z, q z ∂ν) ≤ 6 * L^2 := by
    dsimp only [q]
    rw [integral_add (int (hg.const_mul 2)) (integrable_const _), integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith only [hgL]
  have hroot : Real.sqrt (∫ z, q z ∂ν) ≤ 3 * L := by
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) hL)).mpr
    exact hqL.trans (by nlinarith only [sq_nonneg L])
  calc
    _ ≤ ∫ z, Real.sqrt (b z) * Real.sqrt (q z) ∂ν :=
      integral_mono (int hf.abs) (int (hb.sqrt.mul hq.sqrt)) hpoint
    _ ≤ |∫ z, Real.sqrt (b z) * Real.sqrt (q z) ∂ν| := le_abs_self _
    _ ≤ Real.sqrt (∫ z, b z ∂ν) * Real.sqrt (∫ z, q z ∂ν) := by
      simpa only [Real.sq_sqrt (hb₀ _), Real.sq_sqrt (hq₀ _)] using
        (abs_integral_mul_le_sqrt (ρ := ν) (int (hb.sqrt.pow 2)) (int (hq.sqrt.pow 2)))
    _ ≤ Real.sqrt B * (3 * L) :=
      mul_le_mul (Real.sqrt_le_sqrt hbB) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
