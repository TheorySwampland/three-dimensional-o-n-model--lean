module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Normalization

/-! The normalized conditional is a projection onto exactly the original exterior range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open MvPowerSeries

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

variable {P : Module.End ℝ E} {W T : MvPowerSeries ι (Module.End ℝ E)}

theorem normalized_range (hW : constantCoeff W = 1) (hp : P * P = P) :
    C P * normalized P W = normalized P W := by
  have h := congrArg (C P * ·) (balance hW P)
  rw [← mul_assoc,← mul_assoc,denominator,mul_add,mul_sub,mul_one,
    ← map_mul,hp,sub_self,zero_add,← mul_assoc,← map_mul,hp] at h
  have hu := balance hW P
  rw [denominator,add_mul,sub_mul,one_mul,h] at hu
  exact (sub_eq_zero.mp (add_right_cancel (hu.trans (zero_add _).symm))).symm

theorem normalized_fix (hW : constantCoeff W = 1) (hp : P * P = P) :
    normalized P W * C P = C P := by
  apply unique hW P
  rw [← mul_assoc,balance hW P,denominator,add_mul,sub_mul,one_mul,← map_mul,hp,sub_self,zero_add]

theorem normalized_idem (hW : constantCoeff W = 1) (hp : P * P = P) :
    normalized P W * normalized P W = normalized P W := by
  calc
    _ = normalized P W * (C P * normalized P W) := by rw [normalized_range hW hp]
    _ = _ := by rw [← mul_assoc,normalized_fix hW hp,normalized_range hW hp]

theorem normalized_commute (hW : constantCoeff W = 1)
    (hp : Commute (C P) T) (hw : Commute W T) :
    Commute (normalized P W) T := by
  have hc := hp.mul_left hw
  have hd : Commute (denominator P W) T := ((Commute.one_left _).sub_left hp).add_left hc
  change normalized P W * T = T * normalized P W
  apply unique hW P
  rw [← mul_assoc,balance hW P,← mul_assoc,hd.eq,mul_assoc T,balance hW P,hc.eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
