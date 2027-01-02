module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Length
import Mathlib.Tactic.Ring

/-! Fit a symmetric signed time cutoff into the admissible interval of arm lengths at every permitted offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Filter Network Meet
open scoped Topology

variable {κ : Type} {l : Filter ℕ} {w : ℕ → ℝ}

def duration (F : Flow.Frame κ) (b : ℕ) (u : ℤ) : ℕ := ((b:ℤ)+u).toNat/F.long

theorem retained_range (F : Flow.Frame κ) (hw : PositiveScale l w) (b : ℕ) (L : ℝ) :
    ∀ᶠ b' in atTop, ∀ᶠ D in atTop, ∀ᶠ s in l,
      ∀ u : ℤ, (u.natAbs:ℝ) ≤ L*window w s →
        let m := duration F (depth w b' s) u
        2*depth w b s ≤ m ∧ (m:ℝ) ≤ Lag.Band.span F*depth w D s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2*((b:ℝ)+1)*F.long+L)] with b' hb'
  filter_upwards [Window.reserve hw F b'] with D hd
  filter_upwards [hd,hw.large,hw.upper_depth b] with s hs hW hb u hu
  have hh : 2*depth w b s*F.long+u.natAbs ≤ depth w b' s := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (lower_depth w b' s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hW))
    push_cast
    rw [add_mul]
    refine add_le_add ?_ hu
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
      (Nat.cast_nonneg (α := ℝ) F.long)).trans_eq (by ring)
  constructor
  · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero F.long_pos)).mpr
    omega
  refine (Nat.cast_le.mpr ?_).trans hs
  exact (Nat.div_le_self _ _).trans (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
