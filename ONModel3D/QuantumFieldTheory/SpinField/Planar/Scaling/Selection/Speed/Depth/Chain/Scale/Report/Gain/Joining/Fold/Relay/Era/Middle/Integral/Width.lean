module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Domain
import Mathlib.Tactic.Linarith

/-! Use a depth-independent boundary price for both the measured cell and the signed time integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Filter Network WordJet PowerSeries MeasureTheory
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Lag.Puncture.Tile (tiles address Fits)
open Real (exp)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {W G L r U : ℝ} {j k M : ℕ}
    {f : Site → Direction} {g : Point 2 → Direction} {z : Point 2}
    {T : Set (Point 2)} {S : Finset Site}
local notation "a₀" => Subtype.val (Signal.step F j)

def widthPrice (F : Flow.Frame κ) (G L : ℝ) := max 0 (overhead F G L) + 3

theorem width_bound (hW : 1 ≤ W) (hr : r ∈ Set.Icc (0:ℝ) 1) (F : Flow.Frame κ)
    (G L : ℝ) (M : ℕ) :
    r^(M+2) + 2*exp (overhead F G L * W) + r^M ≤ exp (widthPrice F G L * W) := by
  let A := max 0 (overhead F G L)
  have h₀ : 0 ≤ W := zero_le_one.trans hW
  have h₁ : 1 ≤ exp (A*W) := Real.one_le_exp_iff.mpr (mul_nonneg (le_max_left ..) h₀)
  have h₂ : exp (overhead F G L * W) ≤ exp (A*W) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) h₀)
  have h₃ : 4 ≤ exp (3*W) := by linarith only [hW,Real.add_one_le_exp (3*W)]
  rw [widthPrice,add_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
  change _ ≤ exp (A*W)*4
  linarith only [pow_le_one₀ hr.1 hr.2 (n := M+2),pow_le_one₀ hr.1 hr.2 (n := M),h₁,h₂]

theorem cover (h : ∀ x ∈ T, a₀ * ‖address a₀ z x‖ ≤ U) :
    T ⊆ tiles a₀ z (box ⌊F.period^j*U⌋₊) := by
  intro x hx
  have he := h x hx
  change (F.period^j)⁻¹ * _ ≤ U at he
  rw [inv_mul_le_iff₀ (pow_pos F.period_pos _)] at he
  exact Tile.mem_tiles.mpr ((Belt.mem_floor ((norm_nonneg _).trans he)).mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
