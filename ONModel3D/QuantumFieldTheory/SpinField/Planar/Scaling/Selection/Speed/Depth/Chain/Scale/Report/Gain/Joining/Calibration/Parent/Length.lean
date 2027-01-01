module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Shell

/-! A single fixed physical spacing serves all parent levels.
The normalized broad input is one period larger than the other slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow
open Critical (Spacing)
open Letter.Period.Magnetic.Report (tile)
open Slot (scale scale_val scale_lattice)

variable {κ : Type} {F : Frame κ} {u r δ : ℝ}

structure Length (F : Frame κ) (u r δ : ℝ) where
  index : ℕ
  spacing : r = (Slot.scale F (index+1)).val
  edge : 1/2+δ + u ≤ 1
  slack : 0 < δ
  lower : 1/3 ≤ u
  ratio : 3 ≤ F.ratio.val

namespace Length

variable (p : Length F u r δ)

def width (F : Frame κ) (δ : ℝ) := (1/2+δ)/F.ratio.val

include p

theorem positive : 0 < r := p.spacing.symm ▸ (Slot.scale F _).property

theorem broad : Gap.Broad.Width F u (width F δ) := by
  have he : F.ratio.val * width F δ = 1/2+δ := mul_div_cancel₀ _ F.ratio.property.ne'
  have hs : 0 < 1/2+δ := by linarith only [p.slack]
  refine ⟨div_pos hs F.ratio.property,(div_le_iff₀ F.ratio.property).mpr ?_,he.symm ▸ p.edge⟩
  nlinarith only [p.ratio,p.lower,p.edge]

theorem zoom_mul : F.ratio.val^p.index * r = F.ratio.val⁻¹ := by
  conv => lhs; rhs; rw [p.spacing]
  rw [scale_val,pow_succ,mul_inv,mul_comm _ F.ratio.val⁻¹,mul_left_comm,
    mul_inv_cancel₀ (pow_pos F.ratio.property _).ne',mul_one]

theorem room : F.ratio.val^p.index * (r*(1/2+δ)) = width F δ := by
  rw [← mul_assoc,p.zoom_mul,width,div_eq_inv_mul (1/2+δ)]


def up : Zoom F (r*(1/2+δ)) u where
  factor := ⟨F.ratio.val^p.index,pow_pos F.ratio.property _⟩
  period := by
    refine ⟨((F.long*p.index:ℕ):ℤ),?_⟩
    rw [zpow_natCast,pow_mul]
    rfl
  inside := p.room.trans_le p.broad.le

def down : Zoom F u (r*(1/2+δ)) where
  factor := Slot.scale F (p.index+1)
  period := ⟨_,Slot.scale_lattice _ _⟩
  inside := by
    rw [← p.spacing]
    exact mul_le_mul_of_nonneg_left (by linarith only [p.edge,p.slack]) p.positive.le

theorem first (m : ℕ) :
    r*(tile F m 1).val*p.up.factor.val = (tile F m 0).val := by
  change r*(F.ratio.val^1 / _)*F.ratio.val^p.index = _
  rw [pow_one,mul_right_comm,mul_comm r,p.zoom_mul,← mul_div_assoc,
    inv_mul_cancel₀ F.ratio.property.ne',one_div,Letter.Period.Magnetic.Report.tile_zero]

end Length
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
