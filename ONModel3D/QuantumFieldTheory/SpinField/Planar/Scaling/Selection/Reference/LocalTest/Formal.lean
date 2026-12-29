module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Range

/-! For the normalized operator, equality is detected before division by every exterior reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open MvPowerSeries Action Action.Series

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

variable {P U : Module.End ℝ E} {W : MvPowerSeries ι (Module.End ℝ E)}

theorem normalized_same (hW : constantCoeff W = 1) (P : Module.End ℝ E) (x y : Series ι E) :
    operate (normalized P W) x = operate (normalized P W) y ↔
      linear P (operate W x) = linear P (operate W y) := by
  constructor
  · intro h
    have he := congrArg (operate (denominator P W)) h
    rwa [← operate_mul,← operate_mul,balance hW P,operate_mul,operate_mul,operate_C,operate_C] at he
  intro h
  simp only [normalized,operate_mul,operate_C,h]

theorem normalized_fixed (hW : constantCoeff W = 1) (hp : P * P = P)
    (x : Series ι E) (hx : linear P x = x) : operate (normalized P W) x = x := by
  calc
    _ = operate (normalized P W) (operate (C P) x) := by rw [operate_C,hx]
    _ = _ := by rw [← operate_mul,normalized_fix hW hp,operate_C,hx]

theorem normalized_twice (hW : constantCoeff W = 1) (hp : P * P = P) (x : Series ι E) :
    operate (normalized P W) (operate (normalized P W) x) = operate (normalized P W) x := by
  rw [← operate_mul,normalized_idem hW hp]

theorem normalized_mask (hW : constantCoeff W = 1) (hp : Commute P U)
    (hw : ∀ d, Commute (coeff d W) U) (x : Series ι E) :
    operate (normalized P W) (linear U x) = linear U (operate (normalized P W) x) := by
  have ht : Commute W (C U) := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_mul_C,coeff_C_mul]
    exact hw d
  have hu : Commute (C P : MvPowerSeries ι _) (C U) := hp.map (C (σ := ι))
  rw [← operate_C,← operate_mul,(normalized_commute hW hu ht).eq,operate_mul,operate_C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
