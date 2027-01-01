module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sweep
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep both measured terminal bounds until after attaching the volume. Their minimum decays exponentially in the physical depth and geometrically in the remaining length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Real (log exp)

variable {ρ γ σ u : ℝ}

theorem interpolate (hρ : 0 < ρ) (hρ' : ρ < 1) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hu : 0 < u) :
    ∃ c > (0:ℝ), ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∀ j n : ℕ, u * j ≤ n → ρ^n ≤ exp (-c * j)) ∧
      ∀ (j l : ℕ) {A x : ℝ}, 0 ≤ A → x ≤ A * ρ^l → x ≤ A * exp (γ * l - σ * j) →
        x ≤ A * exp (-c * j) * q^l := by
  let d := -log ρ
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hρ hρ')
  let t := d/(2*(γ+d))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    rw [show t = d/(2*(γ+d)) by rfl,div_lt_one (by positivity)]
    linarith
  have ht₀ : t * (γ+d) = d/2 := by
    unfold t
    have h₀ : 0 < γ + d := by positivity
    field_simp
  let c := min (d*u) (t*σ)
  have hc : 0 < c := lt_min (mul_pos hd hu) (mul_pos ht hσ)
  have hr (n : ℕ) : ρ^n = exp (-d*n) := by
    unfold d
    rw [neg_neg,mul_comm,Real.exp_natCast_mul,Real.exp_log hρ]
  refine ⟨c,hc,exp (-(d/2)),Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),?_,?_⟩
  · intro j n hn
    rw [hr,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hn hd.le,
      mul_le_mul_of_nonneg_right (show c ≤ d*u from min_le_left _ _) (Nat.cast_nonneg (α := ℝ) j)]
  intro j l A x hA hx hy
  rw [hr] at hx
  rw [mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
  have he := congrArg (· * (l:ℝ)) ht₀
  have hc' := mul_le_mul_of_nonneg_right (show c ≤ t*σ from min_le_right _ _)
    (Nat.cast_nonneg (α := ℝ) j)
  rcases le_total (-d * l) (γ * l - σ * j) with h|h
  · refine hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    linarith only [mul_le_mul_of_nonneg_left h ht.le,he,hc']
  refine hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'.le),he,hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
