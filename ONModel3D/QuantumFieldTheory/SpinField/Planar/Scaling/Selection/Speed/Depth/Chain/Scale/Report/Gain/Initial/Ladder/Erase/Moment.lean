module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Copy

/-! The contribution lost to erasure has variance at most
the erasure probability times the original absolute quadratic form.
Only the one-site marginal is needed in this comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Recovery.Letter
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν π : ProbabilityMeasure Ω} (e : Tag.Gain) (r : Site → I) (w : Site → ℝ)

def deleted (a : I → Bool) (x : Site) := if a (r x) then w x else 0

theorem variance (hν : IsFreeBoundaryState betaChi ν) (S : Finset Site) :
    (coins e I).mean (fun a => Signal.variance ν S (deleted r w a)) ≤
      e.val * Signal.variance ν S w := by
  unfold Signal.variance
  rw [Law.mean_sum _ _ (fun x a => ∑ y ∈ S,
    |deleted r w a x| * |deleted r w a y| * twoPoint ν (y-x)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Law.mean_sum _ _ (fun y a => |deleted r w a x| * |deleted r w a y| *
    twoPoint ν (y-x)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← erased e (r x)]
  refine Law.mean_mono _ fun a => ?_
  by_cases hx : a (r x) = true
  · by_cases hy : a (r y) = true
    · simp [deleted,hx,hy]
    simp [deleted,hx,hy]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Threshold.twoPoint_nonneg hν _)
  simp [deleted,hx]

theorem mean (hν : IsFreeBoundaryState betaChi ν) {S : Finset Site}
    (hπ : FreeExterior π S) (hw : Signal.variance ν S w ≤ 1) (j : Fin 2) :
    (coins e I).mean (fun a => ∫ σ, |Signal.field S (deleted r w a) j σ| ∂π.toMeasure) ≤
      Real.sqrt e.val := by
  apply le_trans (le_abs_self _)
  apply (sq_le_sq.mp ?_).trans_eq (abs_of_nonneg (Real.sqrt_nonneg e.val))
  rw [Real.sq_sqrt e.pos.le]
  refine (Law.square_mean_le _ _).trans ((Law.mean_mono _ ?_).trans
    ((variance e r w hν S).trans (mul_le_of_le_one_right e.pos.le hw)))
  intro a
  have h := Recovery.Layer.Match.moment hν hπ (deleted r w a) j 1
  norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,mul_one,pow_one] at h
  exact (integral_abs_sq_le _ (Signal.continuous_field S (deleted r w a) j)).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
