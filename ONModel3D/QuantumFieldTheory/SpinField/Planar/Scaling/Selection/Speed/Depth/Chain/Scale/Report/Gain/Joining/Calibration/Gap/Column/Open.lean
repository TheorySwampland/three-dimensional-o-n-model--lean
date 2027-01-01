module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Read
import Mathlib.Tactic.Linarith

/-! Leave one additional long step of room at each picked site.
The resulting placement is open at every slot, which permits exact
substitution even in the presence of old exterior marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow
open Slot (scale Room)
open Letter.Period.Magnetic.Initial.Place (Open)
open Acceleration.Menu (Fits Size)

variable {κ : Type} {F : Frame κ} {m j n : ℕ} {u r γ : ℝ}
    {η : Wide} {p : Flow.Pattern}

theorem shorter (h : Room F u η γ) (n : ℕ) :
    (scale F (n+1)).val ≤ (scale F n).val*u := by
  have hb : 3 ≤ F.ratio.val := by nlinarith only [h.fit.protect,h.fit.ratio]
  have hi : F.ratio.val⁻¹ ≤ u := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hb).trans h.lower
  rw [Slot.scale_val,Slot.scale_val,pow_succ,mul_inv]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (pow_nonneg F.ratio.property.le _))

theorem sharpen (h : Room F u η γ) (b : Size F r j n) :
    Size F r j (n+1) := by
  have hle := (shorter h n).trans
    (mul_le_of_le_one_right (scale F n).property.le (by linarith only [h.upper]))
  exact ⟨b.positive,b.small,b.inner,hle.trans b.narrow,hle.trans b.separate⟩

theorem open_slot (h : Room F u η γ) (b : Fits F u r m j n p)
    (c : Fits F u r m j (n+1) p) (i : Fin p.size) : Open c.layout i := by
  have hle := (shorter h n).trans
    (mul_le_of_le_one_right (scale F n).property.le (by linarith only [h.upper]))
  constructor
  · exact (add_le_add le_rfl (shorter h n)).trans (b.inside i)
  intro l hil
  exact (add_le_add (shorter h n) (mul_le_mul_of_nonneg_right hle
    ((by norm_num : (0:ℝ) ≤ 1/3).trans h.lower))).trans (b.apart _ _ hil)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end
