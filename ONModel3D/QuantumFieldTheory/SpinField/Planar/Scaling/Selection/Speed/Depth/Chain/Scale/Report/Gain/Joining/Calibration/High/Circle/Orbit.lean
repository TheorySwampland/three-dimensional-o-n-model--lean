module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action

/-! The same operator is used at each step of the lifted orbit. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)

variable {ι X Y Z : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {n M : ℕ} {f : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)

theorem apply_pow {A : (ι → ℝ) → X →L[ℝ] X} (ha : AnalyticAt ℝ A 0) (j : ℕ) :
    Recovery.apply (expand hn ψ (fun z => A z ^ j)) = Recovery.apply (expand hn ψ A) ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero]
    rw [expand_const,Power.apply_pure]
    rfl
  | succ j ih =>
    simp only [pow_succ]
    exact (apply_comp hn ψ (matrix_powers ha j) ha).trans
      (congrArg (fun T => T.comp (Recovery.apply (expand hn ψ A))) ih)

omit [CompleteSpace X] in
theorem apply_orbit {A : (ι → ℝ) → Y →L[ℝ] Y}
    {B : (ι → ℝ) → X →L[ℝ] Y} {C : (ι → ℝ) → Y →L[ℝ] Z}
    (hc : AnalyticAt ℝ C 0) (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (j : ℕ) (x : Values n X) :
    Recovery.apply (expand hn ψ (fun z => (C z).comp (((A z)^j).comp (B z)))) x =
      Recovery.apply (expand hn ψ C)
        ((Recovery.apply (expand hn ψ A)^j) (Recovery.apply (expand hn ψ B) x)) := by
  rw [apply_comp hn ψ hc (analytic_comp (matrix_powers ha j) hb),
    apply_comp hn ψ (matrix_powers ha j) hb,apply_pow hn ψ ha]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
