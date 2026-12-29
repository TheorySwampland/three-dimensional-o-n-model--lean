module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Convolution

/-! Normalize conditional weights by inverting a unit on the exterior test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open MvPowerSeries

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

variable (P : Module.End ℝ E) (W : MvPowerSeries ι (Module.End ℝ E))

/-- On the range of the undeformed deletion this is the conditional denominator. -/
def denominator := 1 - C P + C P * W

def normalized := invOfUnit (denominator P W) 1 * (C P * W)

variable {P W}

theorem normalizer (hW : constantCoeff W = 1) (P : Module.End ℝ E) :
    constantCoeff (denominator P W) = 1 := by
  rw [denominator,map_add,map_sub,map_one,map_mul,constantCoeff_C,hW,mul_one,sub_add_cancel]

theorem normalized_initial (hW : constantCoeff W = 1) (P : Module.End ℝ E) :
    constantCoeff (normalized P W) = P := by
  simp only [normalized,map_mul,constantCoeff_invOfUnit,inv_one,Units.val_one,constantCoeff_C,hW,
    one_mul,mul_one]

theorem balance (hW : constantCoeff W = 1) (P : Module.End ℝ E) :
    denominator P W * normalized P W = C P * W := by
  rw [normalized,← mul_assoc,mul_invOfUnit _ 1 (normalizer hW P),one_mul]

theorem unique (hW : constantCoeff W = 1) (P : Module.End ℝ E)
    {x y : MvPowerSeries ι (Module.End ℝ E)}
    (h : denominator P W * x = denominator P W * y) : x = y := by
  have ht := congrArg (invOfUnit (denominator P W) 1 * ·) h
  rwa [← mul_assoc,← mul_assoc,invOfUnit_mul _ 1 (normalizer hW P),one_mul,one_mul] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
