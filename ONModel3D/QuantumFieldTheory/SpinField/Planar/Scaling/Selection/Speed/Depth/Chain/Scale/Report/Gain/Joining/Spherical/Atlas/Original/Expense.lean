module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the exact price of undoing the temporary shortening.
The positive width pays once per leg, and the finitely many larger
legs contribute a single finite constant per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original
open Slot (Local)
variable {κ : Type} {F : Frame κ} {u τ : ℝ}
    {s : Resolution} {m : ℕ} {i : Fin (s.count m)}

namespace Guard

variable (g : Guard s m i τ F.protect)

variable (Δ : ℝ)

def expense (w : Family) := ∏ j, ((g.factor (w.2 j).first)^Δ)⁻¹

theorem expense_pos (w : Family) : 0 < g.expense Δ w :=
  prod_pos fun _ _ => inv_pos.mpr (Real.rpow_pos_of_pos (g.factor_pos _) _)

theorem measurable_expense : Measurable (g.expense Δ) :=
  by
    apply measurable_family
    intro n
    change Measurable (fun x : Fin n → Item => ∏ j, ((g.factor (x j).first)^Δ)⁻¹)
    refine Finset.measurable_prod _ fun j _ => ?_
    exact ((g.measurable_factor.comp (Item.measurable_first.comp
      (measurable_pi_apply j))).pow_const Δ).inv

theorem expense_eq (w : Family) :
    g.expense Δ w = ((g.threshold ^ Δ)⁻¹)^(g.large w).card * (τ^Δ)^w.1 := by
  have he (r : ℝ) : ((g.factor r)^Δ)⁻¹ =
      (if g.threshold < r then (g.threshold^Δ)⁻¹ else 1) * τ^Δ := by
    rw [factor]
    have ht := (zero_lt_one.trans g.paid).le
    split
    · rw [Real.div_rpow g.pos.le ht,inv_div,div_eq_mul_inv,mul_comm]
    rw [Real.div_rpow zero_le_one ht,Real.one_rpow,inv_div,div_one,one_mul]
  simp only [expense,he,prod_mul_distrib,← prod_filter,prod_const,card_univ,Fintype.card_fin,large]

variable {η : Wide}

theorem paid_bound (h : Fit F) (hu : u < 1/2) (hd : 0 < Δ)
    (he : τ^Δ = Real.exp η.val) :
    ∃ C > (0:ℝ), ∀ w : Local F u, Plain w.val →
      g.expense Δ w.val * F.cost^w.val.1 ≤ C * Slot.price F η.val w.val := by
  obtain ⟨n,hn⟩ := g.few h hu
  let rate := (g.threshold^Δ)⁻¹
  have ht : 0 < rate := inv_pos.mpr (Real.rpow_pos_of_pos g.pos _)
  have h₁ : 1 ≤ rate := one_le_inv₀ (Real.rpow_pos_of_pos g.pos _) |>.mpr
    (Real.rpow_le_one g.pos.le g.upper hd.le)
  refine ⟨rate^n,pow_pos ht _,fun w hw => ?_⟩
  have hz : Flow.count w.val.2 = 0 := sum_eq_zero fun j _ => hw j
  have hg : 0 ≤ gaps w.val.2 2 := Volume.nonneg _ _ _
  have hs : (w.val.1 : ℝ) ≤ Slot.size F w.val := by
    rw [Slot.size,hz,Nat.cast_zero]
    linarith only [mul_nonneg (gapRate_pos F.ratio.val).le hg]
  rw [expense_eq,he,Slot.price,hz,pow_zero,mul_one,mul_assoc,mul_comm _ (F.cost^w.val.1)]
  have hc := F.cost_pos
  refine mul_le_mul (pow_le_pow_right₀ h₁ (hn w hw))
    (mul_le_mul_of_nonneg_left ?_ (pow_pos hc _).le) (by positivity) (pow_pos ht _).le
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left hs η.nonneg

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
