module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Admit
import Mathlib.Tactic.Positivity

/-! The complex extension of the actual multi-input map has the charge required by the physical grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Acceleration.Scalar
open Real (exp)

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) (hu : u ∈ source n b A ha)
    (y : Finset (Cell n))

theorem paid {D c B e : ℝ} (hD : 1+‖S‖*‖P‖ ≤ D)
    (hc : 0 < c) (he : 1 ≤ e) (ht : 0 ≤ M.toll A) (hB : (b:ℝ)^M.exponent ≤ B) (L : ℝ) :
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : u => Hull (Common E)) (Hull (Common E)),
      ‖f‖ ≤ share (M.toll A) L u * multiplier L (c*(e*D)*B*2) ^ u.card ∧
      ∀ x : ↥u → Common E, f (fun i => embed _ (c⁻¹ • x i)) =
        embed _ (e • assembly hn hb' hb hA hL S P hu y x) := by
  have hD' : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have he' := zero_le_one.trans he
  have hB' : 0 ≤ B := (Real.rpow_nonneg (Nat.cast_nonneg b) _).trans hB
  refine registration hu hc ht (one_le_mul_of_one_le_of_one_le he hD') hB' L
    (e • assembly hn hb' hb hA hL S P hu y) ?_
  rw [norm_smul,Real.norm_of_nonneg he',mul_assoc e]
  refine mul_le_mul_of_nonneg_left ((assembly_cost hn hb' hb hA hL S P hu y).trans ?_) he'
  refine mul_le_mul hD (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_ (zero_le_one.trans hD')
  · exact prod_le_prod₀ (fun _ _ => by unfold Model.tariff; positivity)
      (fun _ _ => mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
  · unfold Model.tariff
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
