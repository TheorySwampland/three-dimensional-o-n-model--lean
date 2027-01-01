module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Narrow

/-! The ratio is larger than the protection multiplier. Rounding
the template unit to the same lattice as the menu spacing therefore
keeps the full gap between the chosen positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Filter
open Network.Flow.Slot (scale scale_val Room)
open Acceleration.Menu (Size Fits location)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Foundation (Point)
open Critical
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u γ d : ℝ} {θ : Wide} {j i m : ℕ}

theorem scale_mono {a b : ℕ} (h : a ≤ b) :
    (scale F b).val ≤ (scale F a).val := by
  rw [scale_val,scale_val,← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos F.ratio.property _) (pow_le_pow_right₀ F.ratio_ge h)

theorem scale_add (a b : ℕ) :
    (scale F (a+b)).val = (scale F a).val * (scale F b).val := by
  rw [scale_val,scale_val,scale_val,pow_add,mul_inv]

theorem discrete (h : Fit F) (b : Size F d j i)
    (hu : ∃ k, F.ends.unit.val = (scale F k).val) :
    (scale F i).val ≤ (scale F j).val * F.ends.unit.val := by
  obtain ⟨k,hk⟩ := hu
  rw [hk,← scale_add]
  suffices j+k ≤ i by exact scale_mono this
  by_contra! hlt
  have hs : (scale F i).val ≤ (scale F (j+k)).val * F.protect := by
    rw [scale_add,mul_assoc,mul_comm _ F.protect,← hk]
    exact b.separate
  have hb : F.protect < F.ratio.val :=
    (le_self_pow₀ h.one (by decide : (2:ℕ) ≠ 0)).trans_lt h.ratio
  have ht := scale_mono (F := F) (show i+1 ≤ j+k from hlt)
  have he : (scale F (i+1)).val * F.ratio.val = (scale F i).val := by
    rw [scale_add,scale_val F 1,pow_one,mul_assoc,inv_mul_cancel₀ F.ratio.property.ne',mul_one]
  exact (not_lt_of_ge hs) ((mul_lt_mul_of_pos_left hb (scale F (j+k)).property).trans_le
    ((mul_le_mul_of_nonneg_right ht F.ratio.property.le).trans_eq he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
