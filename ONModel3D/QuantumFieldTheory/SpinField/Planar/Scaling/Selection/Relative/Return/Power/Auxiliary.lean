module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Increasing the auxiliary-panel ratio pays a prescribed inverse
power without changing the height grid or the growth exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open StatisticalMechanics NonGaussian
open Equator.Window.Ramp
open Equator.Window.Ramp.Shell (Origin Range)
open Equator.Window.Ramp.Budget.Plan.Scale (step)

theorem choose_origin {ν : Channel.State} (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ o : Origin ν, (k : ℝ) ≤ (o.l : ℝ) * o.d.α := by
  obtain ⟨o, _, _, _⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨l, hl⟩ := exists_nat_ge ((k : ℝ) / o.d.α)
  have h : (k : ℝ) ≤ (l : ℝ) * o.d.α := (div_le_iff₀ o.d.pos).mp hl
  let L := max o.l l
  have h₁ : o.l ≤ L := le_max_left _ _
  have h₂ : l ≤ L := le_max_right _ _
  have h' : (k : ℝ) ≤ (L : ℝ) * o.d.α :=
    h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) o.d.pos.le)
  refine ⟨{o with l := L, power := ⟨o.power.large.trans h₁, ?_⟩}, h'⟩
  exact o.power.small.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) o.d.pos.le)

theorem auxiliary_error {d : Rate} {l k : ℕ} {M δ m C : ℝ}
    (h : Range d l M δ m) (hk : (k : ℝ) ≤ (l : ℝ) * d.α)
    (hc : 2048 * d.C ^ 2 ≤ C) :
    d.limit (m ^ l) ≤ C / m ^ k := by
  have hp : 0 < m := zero_lt_one.trans_le h.one
  have ha : m ^ k ≤ (m ^ l) ^ d.α := by
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h.one hk
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1024 * d.C ^ 2)
    (by positivity) ha).trans (div_le_div_of_nonneg_right
      (by linarith [sq_nonneg d.C]) (pow_nonneg hp.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
