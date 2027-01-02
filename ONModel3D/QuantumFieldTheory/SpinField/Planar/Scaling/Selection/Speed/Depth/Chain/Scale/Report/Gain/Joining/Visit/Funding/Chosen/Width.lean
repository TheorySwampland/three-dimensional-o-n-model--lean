module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Quote
import Mathlib.Tactic.Positivity

/-! Choose both working widths from the period, the two exterior width bounds, and the fixed dimension margin. In particular the chosen widths do not use the later transport cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Network Network.Flow
open Letter.Period.Magnetic
variable {κ : Type} (F : Frame κ) (b η : Wide) (σ : ℝ)

def preWidth :=
  min (min (b.val/2) (η.val/2)) (min (1/10) (σ/(1+|Placement.loss F 1|)))

def preWeak := preWidth F b η σ / 2

theorem preWidth_pos (hb : 0 < b.val) (hη : 0 < η.val) (hσ : 0 < σ) :
    0 < preWidth F b η σ :=
  lt_min (lt_min (half_pos hb) (half_pos hη))
    (lt_min (by norm_num) (div_pos hσ (by positivity)))

theorem preWeak_pos (hb : 0 < b.val) (hη : 0 < η.val) (hσ : 0 < σ) :
    0 < preWeak F b η σ := half_pos (preWidth_pos F b η σ hb hη hσ)

theorem preWidth_bid (hb : 0 < b.val) : preWidth F b η σ < b.val :=
  ((min_le_left _ _).trans (min_le_left ..)).trans_lt (half_lt_self hb)

theorem preWidth_outer (hη : 0 < η.val) : preWidth F b η σ < η.val :=
  ((min_le_left _ _).trans (min_le_right ..)).trans_lt (half_lt_self hη)

theorem preWidth_small : preWidth F b η σ ≤ 1/10 :=
  (min_le_right _ _).trans (min_le_left ..)

theorem preWidth_loss (hσ : 0 < σ) : Placement.loss F (preWidth F b η σ) ≤ σ := by
  have hp : 0 ≤ preWidth F b η σ := by
    have hb := b.nonneg
    have hη := η.nonneg
    unfold preWidth
    positivity
  have hc : preWidth F b η σ ≤ σ/(1+|Placement.loss F 1|) :=
    (min_le_right _ _).trans (min_le_right ..)
  have he : Placement.loss F (preWidth F b η σ) = preWidth F b η σ * Placement.loss F 1 := by
    rw [Placement.loss,Placement.loss,one_mul]
  rw [he]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (le_add_of_nonneg_left zero_le_one)) hp).trans ((le_div_iff₀ (by positivity)).mp hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
