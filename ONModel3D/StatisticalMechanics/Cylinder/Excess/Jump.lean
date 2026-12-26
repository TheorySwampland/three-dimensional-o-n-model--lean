module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Bound
import Mathlib.Tactic

/-! Two upper-end values and the susceptibility bound suffice on the common interval.
The short omitted interval only costs its width times the deterministic speed bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

open Shape (widths)

theorem high_abs (h : High N β ρ m (fun L => upper δ L / 4))
    (h' : High N β ρ m (fun L => upper δ L / 2)) :
    Tendsto (fun L => (2 * |gap N L β ρ m (upper δ L / 4)| +
      |gap N L β ρ m (upper δ L / 2)|) / L.val) widths (𝓝 0) := by
  unfold High at h h'
  exact ((h.abs.const_mul 2).add h'.abs).div_atTop Skew.width_limit

theorem lower_limit (hδ : 0 < δ) (hd : δ < 1/4)
    (he : Shape.Estimate N β ρ m 1 (lower δ) (upper δ))
    (h : High N β ρ m (fun L => upper δ L / 4))
    (h' : High N β ρ m (fun L => upper δ L / 2)) :
    Tendsto (fun L => gap N L β ρ m (lower δ L) / L.val) widths (𝓝 0) := by
  obtain ⟨C, -, hc⟩ := bound hδ he
  have ht := (high_abs h h').add ((fourth_small hd).const_mul (2*C))
  rw [mul_zero, add_zero] at ht
  refine tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht)
  filter_upwards [hc, (lower_small hδ).eventually_lt_const zero_lt_one,
    (upper_far hδ).eventually_gt_atTop 4] with L hC h₁ h₂
  have hb : lower δ L < upper δ L / 4 := h₁.trans (by linarith)
  have hback := Shape.backward (lower_pos δ L) hb
    (fun t _ => gap_deriv N L β ρ m t) (fun t _ => slope_deriv N L β ρ m t) hC
  rw [show 2*(upper δ L / 4) = upper δ L / 2 by ring] at hback
  rw [Function.comp_apply, abs_div, abs_of_pos (Shape.width_pos L)]
  refine (div_le_div_of_nonneg_right hback (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem jump_limit (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/4)
    (he : Shape.Estimate N β ρ m 1 (lower δ) (upper δ))
    (h : High N β ρ m (fun L => upper δ L / 4))
    (h' : High N β ρ m (fun L => upper δ L / 2)) :
    Tendsto (fun L => jump N L β / L.val) widths (𝓝 0) := by
  have ht := (lower_limit hδ hd he h h').abs.add ((lower_small hδ).const_mul (16 * (ρ/m)))
  rw [abs_zero, mul_zero, add_zero] at ht
  refine tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
    (squeeze_zero (fun _ => abs_nonneg _) (fun L => ?_) ht)
  have hp := Shape.width_pos L
  simp only [Function.comp_apply, abs_div, abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (jump_le N L β hρ hm (lower_pos δ L)) hp.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
