module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion

/-! Specialization commutes with the finite real weighted sum of analytic child readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open Reference.Substitution (Realizes)

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    {Z : ι → MvPowerSeries ι ℝ} {M n : ℕ}

theorem specialize_weighted (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (w : J → ℝ) (f : J → (ι → ℝ) → ℝ) (ha : ∀ i, AnalyticAt ℝ (f i) 0) :
    specialize ψ (formal (fun x => ∑ i, w i * f i x)) =
      ∑ i, algebraMap ℝ (Jet ℂ n) (w i) * specialize ψ (formal (f i)) := by
  rw [formal_sum (u := fun i x => w i * f i x) (fun i => analyticAt_const.mul (ha i)),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formal_mul (f := fun _ => w i) (g := f i) analyticAt_const (ha i),
    (realized analyticAt_const).unique (Realizes.const (w i)),c_eq_algebraMap,map_mul,
    AlgHom.commutes]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
