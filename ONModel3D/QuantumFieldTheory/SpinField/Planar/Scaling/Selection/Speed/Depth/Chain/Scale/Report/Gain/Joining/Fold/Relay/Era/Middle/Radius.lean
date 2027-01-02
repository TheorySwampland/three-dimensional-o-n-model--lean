module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Depth

/-! Track the signed observation offset in the exact terminal volume, before any rounding of template locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network Lag
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j i K n : ℕ} {v : ℤ}


theorem high (F : Flow.Frame κ) (hC : 2 ≤ C) (hv : 2*v.natAbs ≤ j) :
    (Lag.Axis.scale F (delay (C*j) j v) (C*j)).val = F.period^v * F.period^j := by
  have hh := (fit hC hv).1
  have he : (C*j:ℕ) = (j+v).toNat + delay (C*j) j v := (Nat.add_sub_of_le hh).symm
  have hn : (((j+v).toNat:ℕ):ℤ) = v+j := by omega
  rw [Band.scale_div,div_eq_iff (pow_pos F.period_pos _).ne']
  conv_lhs => rw [he,pow_add]
  rw [← zpow_natCast F.period (j+v).toNat,hn,zpow_add₀ F.period_pos.ne',zpow_natCast]

theorem radius (F : Flow.Frame κ) (hC : 2 ≤ C) (hv : 2*v.natAbs ≤ j) (n : ℕ) :
    (Lag.Axis.scale F (delay (C*j) j v+n*F.long) (C*j)).val * F.ratio.val^n =
      F.period^v * F.period^j := by
  rw [mul_comm,← high F hC hv]
  exact congrArg Subtype.val (Lag.Axis.spread F (delay (C*j) j v) (C*j) n)

theorem limit (h : (i:ℝ) ≤ Band.span F * j) : 4*(i*F.long) ≤ j := by
  rw [Band.span,← div_eq_inv_mul,le_div_iff₀
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero F.long_pos)))] at h
  rw [mul_left_comm] at h
  exact_mod_cast h

theorem phase (hv : 4*v.natAbs ≤ j) (h : (i:ℝ) ≤ Band.span F * j) :
    2*(v-(i*F.long:ℕ)).natAbs ≤ j := by
  have hh := limit h
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
