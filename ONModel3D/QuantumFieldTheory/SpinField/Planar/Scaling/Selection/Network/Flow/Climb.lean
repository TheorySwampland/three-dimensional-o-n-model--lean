module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The powers used in a chain around a magnetic point. The unit factor
has exponent strictly smaller than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel UnitTwoPoint)
open Mobius.Table (Kit Sound)

namespace Frame

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Δ : ℝ} {k : Kit κ} {o : F.Tables}

theorem geometric_form (S : F.Quantity o ℕ) (hS : S.weight = Weight.one)
    (V : Family → ℝ) (n : ℕ) :
    (F.geometric S hS).form V n =
      (if n = 0 then 1 else 0) + S.form V (n-1) * (if n = 0 then 0 else F.ratio.val⁻¹) := by
  rw [geometric,Symbol.sum]
  dsimp only
  rw [Fintype.sum_bool]
  rfl

variable [Fintype κ]
variable (h : Fit F) (hs : Sound K Δ k F.protect F.ratio.val) (hp : UnitTwoPoint K Δ)
    (hV : Steady F.cost F.period_pos o (reference K Δ k F.protect F.ratio.val))
include h hs hp

theorem gauge_small (hΔ : Δ < 1) {m : ℕ} (hm : m ≠ 0)
    (hc : ∀ j, F.fee (F.gaugePair m j) ≤ F.bound)
    (hn : bounded ((F.couples o m).form (reference K Δ k F.protect F.ratio.val)) 1 ≠ 0) :
    |(F.finer m).val| * ‖bounded ((F.gauge hV m hn).form (reference K Δ k F.protect F.ratio.val)) ()‖ < 1 := by
  have hB := pow_pos F.period_pos m
  rw [gauge_form h hs hp hc hV hn,abs_of_pos (F.finer m).property,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hB _).le]
  change (F.period^m)⁻¹ * (F.period^m)^Δ < 1
  rw [inv_mul_lt_iff₀ hB,mul_one]
  exact (Real.rpow_lt_rpow_of_exponent_lt (one_lt_pow₀ F.period_gt hm) hΔ).trans_eq
    (Real.rpow_one _)

variable (hc : ∀ j, F.fee (F.gaugePair F.long j) ≤ F.bound)
    (hn : bounded ((F.couples o F.long).form (reference K Δ k F.protect F.ratio.val)) 1 ≠ 0)
    (hb : |(F.finer F.long).val| * ‖bounded ((F.gauge hV F.long hn).form (reference K Δ k F.protect F.ratio.val)) ()‖ < 1)

include hc

theorem climb_form (n : ℕ) :
    (F.climb hV F.long hn hb).form (reference K Δ k F.protect F.ratio.val) n =
      (F.ratio.val^n)⁻¹ * (F.ratio.val^Δ)^(n+1) := by
  change powers (F.finer F.long).val (bounded ((F.gauge hV F.long hn).form (reference K Δ k F.protect F.ratio.val)) ()) n = _
  rw [powers_apply hb,gauge_form h hs hp hc hV hn,smul_eq_mul,← inv_pow]
  rfl

theorem climb_geometric (n : ℕ) :
    (F.geometric (F.climb hV F.long hn hb) rfl).form (reference K Δ k F.protect F.ratio.val) n =
      (F.ratio.val^n)⁻¹ * (F.ratio.val^Δ)^n := by
  erw [geometric_form (F.climb hV F.long hn hb) rfl]
  cases n with
  | zero => rw [ite_eq_left rfl,ite_eq_left rfl,mul_zero,add_zero,pow_zero,pow_zero,inv_one,mul_one]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _),zero_add,
      Nat.add_sub_cancel,climb_form h hs hp hV hc hn hb,pow_succ F.ratio.val,mul_inv]
    ring

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
