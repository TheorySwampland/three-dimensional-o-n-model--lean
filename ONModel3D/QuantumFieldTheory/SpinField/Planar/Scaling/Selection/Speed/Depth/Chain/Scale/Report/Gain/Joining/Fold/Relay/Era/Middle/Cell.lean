module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Permit
import Mathlib.Tactic.Linarith

/-! Place the cell in the enlarged domain and retain the scale margin for the original observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Lag.Axis (scale)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j d N B m k i n : ℕ} {v : ℤ}

open Meet (PositiveScale)
variable {S : Filter ℕ} {w : ℕ → ℝ} {A : ℝ}

theorem centers (F : Flow.Frame κ) (hw : PositiveScale S w) (A : ℝ) (hC : 2 ≤ C) :
    ∀ᶠ D in atTop, ∀ᶠ s in S, ∀ p : Site,
      ‖p‖ ≤ F.period^Meet.depth w D s * exp (A*Meet.window w s) →
        ‖p‖ ≤ F.period^(C*Meet.depth w D s) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos F.period_gt)
  filter_upwards [ht.eventually_ge_atTop A] with D hd
  filter_upwards [hw.large] with s hs p hp
  let j := Meet.depth w D s
  have hl : A*Meet.window w s ≤ log F.period*j :=
    (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)).trans
      ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (Meet.lower_depth w D s)
        (Real.log_nonneg F.period_gt.le)))
  have he := Real.exp_le_exp.mpr hl
  rw [mul_comm (log F.period),Real.exp_natCast_mul,Real.exp_log F.period_pos] at he
  have hn : j+j ≤ C*j := by simpa only [two_mul] using Nat.mul_le_mul_right j hC
  exact hp.trans ((mul_le_mul_of_nonneg_left he (pow_pos F.period_pos _).le).trans
    ((pow_add ..).symm.trans_le (pow_le_pow_right₀ F.period_gt.le hn)))

theorem precision {σ : ℝ} (m : ℕ) (hσ : 0 < σ) {P : ℝ} :
    P ≤ Trace.Column.accuracy m σ (P+1) := by
  have hv := Real.log_nonneg (Nat.one_le_cast.mpr
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))
  unfold Trace.Column.accuracy Raw.accuracy Record.radiusCost
  linarith only [hv,hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
