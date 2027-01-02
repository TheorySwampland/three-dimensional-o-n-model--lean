module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Error

/-! A common testing height covers both the original insertion and every retained transfer at the two reference points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Relay.Record (ticket)
open Real (exp)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ σ : ℝ} {B j k l d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}

variable {M C₀ J : ℕ}


def heightPrice (a : Fund ν b D₀ A₀ C b₀ B) (C₁ l : ℕ) :=
  max (testPrice a C₁ l) (4*C₁)

theorem template_price (a : Fund ν b D₀ A₀ C b₀ B) (C₁ l j : ℕ) :
    exp (testPrice a C₁ l * j) ≤ exp (heightPrice a C₁ l * j) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))

theorem initial_price (a : Fund ν b D₀ A₀ C b₀ B) (l : ℕ) (hj : J = C₀*j) :
    exp (4*J) ≤ exp (heightPrice a C₀ l * j) := by
  rw [hj,Nat.cast_mul,← mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
