module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Fix the two requested exponential precisions before any geometric layer, physical test, or insertion radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Filter Finset WordJet PowerSeries TreeJet
open Real (exp log)
open scoped Classical Topology

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    {S : System Ω κ} {k i j l : ℕ}
    {F X O Y : Ω → Direction} {D E H M P ε δ Z L B R : ℝ}

def accuracy (L ε P : ℝ) := L+ε+P+1

def request (l : ℕ) (L ε P H : ℝ) := accuracy L ε P + l*H + 2*ε

def allowance (l : ℕ) (Z H ε δ A : ℝ) (j : ℕ) :=
  Z*Compare.loss l (exp (H*j)) (6*exp (ε*j)) δ (exp (-A*j)*exp (ε*j))

theorem allowance_eq (l : ℕ) (Z H L ε P δ : ℝ) (j : ℕ) :
    allowance l Z H ε δ (request l L ε P H) j =
      (Z*(l*(2+δ)+2)*6) * exp (-(L+ε+P+1)*j) := by
  rw [allowance,Compare.loss,← Real.exp_natCast_mul]
  have he : exp (-(request l L ε P H)*j) * exp (ε*j) * exp (l*(H*j)) * exp (ε*j) =
      exp (-(L+ε+P+1)*j) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,request,accuracy]
    congr 1
    ring
  rw [← he]
  ring

theorem allowance_paid (l : ℕ) (Z H L ε P δ : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      exp (L*j)*(exp (ε*j)*(exp (-accuracy L ε P*j) +
        allowance l Z H ε δ (request l L ε P H) j)) ≤ exp (-P*j) := by
  simp_rw [allowance_eq,accuracy]
  exact error_rate L ε P _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
