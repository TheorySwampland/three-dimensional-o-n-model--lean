module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Series
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Real
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.Positivity

/-! For a linear test the diagonal coefficient of a finite input polynomial
is the original coefficient through its truncation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset PowerSeries Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

theorem jet_linear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] ℝ) (p : FormalMultilinearSeries ℝ X Y) {i n : ℕ} (hi : i ≤ n) (x : X) :
    coeff i (jet (L ∘ p.partialSum (n+1)) x) = L (p i (fun _ => x)) := by
  obtain ⟨r,hr⟩ := polynomial_series p n
  have h := L.comp_hasFPowerSeriesOnBall hr
  rw [coeff_jet,jetValue,h.iteratedFDeriv_eq_sum_of_completeSpace,sum_const,card_univ,
    Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity),ContinuousLinearMap.compFormalMultilinearSeries_apply',
    shortSeries,ite_eq_left hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
