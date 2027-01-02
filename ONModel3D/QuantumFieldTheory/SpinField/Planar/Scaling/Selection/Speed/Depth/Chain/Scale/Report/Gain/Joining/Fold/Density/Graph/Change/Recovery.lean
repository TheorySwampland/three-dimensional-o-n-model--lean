module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Sum
import Mathlib.Tactic.Ring

/-! Extract any lower coefficient after all signed products have been added, paying the inverse radius just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open Cut.Wall (feeAt fee_ge_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c A E ρ a B W : ℝ}
    {r : Realization b t} {f g h : Words t → Direction}

variable (C₀ : Control b t ε j k f g A δ ρ a B W)
include C₀

theorem Control.coeff_bound {i : ℕ} (hi : i ≤ k) (hE : 0 ≤ E) (y : Direction)
    (hy : testNorm k a⁻¹ y ≤ δ * E * exp (W * F.size t)) :
    |coeff i y| ≤ E * ρ := by
  have ha := C₀.radius
  have hh := Refine.recover_radius (inv_pos.mpr (zero_lt_one.trans_le ha))
    (inv_le_one_of_one_le₀ ha) k y
  rw [inv_inv] at hh
  have hc : |coeff i y| ≤ testNorm k 1 y := by
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hi y
  refine (hc.trans hh).trans ((mul_le_mul_of_nonneg_left hy
    (pow_nonneg (zero_le_one.trans ha) _)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left C₀.total hE)

theorem Control.difference (hE : 0 ≤ E) (hh : Controlled t ε j k h A E)
    {i : ℕ} (hi : i ≤ k) :
    |coeff i (differential b t f h - differential b t g h)| ≤ E * ρ := by
  apply C₀.coeff_bound hi hE
  exact terms_change C₀.paid C₀.unit hE C₀.nonneg (C₀.slot h E hE hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
