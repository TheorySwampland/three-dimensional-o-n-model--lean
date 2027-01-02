module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Extract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Separate the fixed geometric growth per step from the small error carried by the last sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet TreeJet Real
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {H K E : ℝ}

variable {B D σ ε τ γ : ℝ} {o : ℕ}

def factor (κ : Type) [Fintype κ] (H K : ℝ) := (Fintype.card κ:ℝ)*((H+K)*5)

def exponent (B D : ℝ) := log (B^3*D)

theorem nonnegative (hB : 1 ≤ B) (hD : 1 ≤ D) : 0 ≤ exponent B D :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hD)

theorem scale (κ : Type) [Fintype κ] (hB : 1 ≤ B) (hD : 1 ≤ D) (H K E : ℝ)
    (l : ℕ) :
    B^(3*l)*(Fintype.card κ * (((H*E+K*E)*D^l)*5)) =
      factor κ H K * exp (exponent B D*l)*E := by
  have hv : 0 < B^3*D := zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hD)
  rw [mul_comm (exponent B D),Real.exp_natCast_mul,exponent,Real.exp_log hv,mul_pow,pow_mul]
  unfold factor
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end
