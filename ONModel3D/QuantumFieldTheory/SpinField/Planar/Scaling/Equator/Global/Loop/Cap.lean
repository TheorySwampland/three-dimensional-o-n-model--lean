module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Latitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strong-source expansion at the three cap radii. The small
remainder is differentiated only through the smooth test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open MeasureTheory Real

variable {η : ℝ × ℝ → ℝ}

private def budget (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |η z| + |fderiv ℝ η z (0, 1)|

private theorem change_le {u v : ℝ → ℝ} {ε : ℝ}
    (h : ∀ z ∈ tsupport η, |u (z.1 - z.2) - v (z.1 - z.2)| ≤ ε ∧
      |u (z.1 + z.2) - v (z.1 + z.2)| ≤ ε ∧ |u z.2 - v z.2| ≤ ε)
    (z : ℝ × ℝ) : ‖latitude η u z - latitude η v z‖ ≤ 2 * ε * budget η z := by
  by_cases hz : z ∈ tsupport η
  · obtain ⟨h₁, h₂, h₃⟩ := h z hz
    let d := fun a => u a - v a
    have he : latitude η u z - latitude η v z =
        (d (z.1 - z.2) + d (z.1 + z.2)) * η z +
          (2 * sin z.1 * d z.2) * fderiv ℝ η z (0, 1) := by
      unfold d latitude
      ring
    have hd : |d (z.1 - z.2) + d (z.1 + z.2)| ≤ 2 * ε := by
      rw [two_mul]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    have hs : |2 * sin z.1 * d z.2| ≤ 2 * ε := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_sin_le_one _) h₃
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) two_pos.le
    rw [Real.norm_eq_abs, he, budget, mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  · simp [latitude, budget, image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]

/-- The estimate only tests the three radii actually used by the
loop. No uniformity near a cap of radius zero or π is necessary. -/
def Expansion (η : ℝ × ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ c ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ T in atTop, 0 ≤ ε T ∧ Integrable (latitude η (u T)) ∧ ∀ z ∈ tsupport η,
      ∀ r ∈ ({z.1 - z.2, z.1 + z.2, z.2} : Set ℝ), |u T r - (a + c T * sin r)| ≤ ε T

/-- The strong-source limit of the signed three-cap formula. -/
theorem Weight.limit {u : ℝ → ℝ → ℝ} {a : ℝ} (h : Weight η) (hu : Expansion η u a) :
    Tendsto (fun T => ∫ z, latitude η (u T) z) atTop (𝓝 (2 * a)) := by
  obtain ⟨c, ε, hε, hdata⟩ := hu
  have hb : Integrable (budget η) :=
    (integrable_of_integral_eq_one h.mass).abs.add h.integrable_deriv.abs
  have ht := (hε.const_mul 2).mul_const (∫ z, budget η z)
  rw [mul_zero, zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hdata] with T hT
  obtain ⟨hi, he⟩ := h.cancel a (c T)
  rw [← he, ← integral_sub hT.2.1 hi, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.const_mul (2 * ε T)) (.of_forall fun z => ?_)
  exact change_le (ε := ε T) (u := u T) (v := fun s => a + c T * sin s)
    (fun p hp => ⟨hT.2.2 p hp _ (by simp), hT.2.2 p hp _ (by simp),
      hT.2.2 p hp _ (by simp)⟩) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
