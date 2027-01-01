module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Segment

/-! The correction at a strictly positive period count starts with
the identity, before the first power of the transfer matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {θ : ℝ} {L : B}

def leading_powers (θ : ℝ) (L : B) : Flow.Seq B :=
  Flow.start 1 + Flow.delay θ 1 (Flow.powers θ L)

def positive_charge (θ : ℝ) (L : B) : Flow.Seq B :=
  segment θ (leading_powers θ L)

variable [CompleteSpace B]

theorem leading_apply (h : |θ| * ‖L‖ < 1) (n : ℕ) :
    leading_powers θ L n = θ^n • L^n := by
  cases n with
  | zero =>
    change (1:B) + 0 = θ^0 • L^0
    rw [add_zero,pow_zero,pow_zero,one_smul]
  | succ n =>
    change 0 + θ • (Flow.powers θ L n * 1) = _
    rw [zero_add,mul_one,Flow.powers_apply h,smul_smul,← pow_succ']

theorem positive_apply (hθ : |θ| * ‖(1:B)‖ < 1) (h : |θ| * ‖L‖ < 1) (n : ℕ) :
    positive_charge θ L n = θ^n • geometric L (.ofNat (n+1)) :=
  segment_sum hθ (u := fun j => L^j) (leading_apply h) n

theorem positive_analytic (h : |θ| * ‖L‖ < 1) :
    AnalyticAt ℝ (positive_charge θ) L :=
  ((segment θ).analyticAt _).comp
    (analyticAt_const.add (((Flow.delay θ (1:B)).analyticAt _).comp (Flow.powers_analytic h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
