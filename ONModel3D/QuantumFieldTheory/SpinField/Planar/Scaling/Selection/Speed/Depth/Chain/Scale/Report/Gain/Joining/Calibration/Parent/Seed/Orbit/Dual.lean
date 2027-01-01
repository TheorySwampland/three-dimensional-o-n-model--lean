module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram

/-! Bound every entry of the same analytic inverse Gram map before taking any sample sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow
open Network.Eliminate (low)
open High (Supply)
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "D" => ((κ → ℝ) →L[ℝ] (κ → ℝ))

def inverse (x : Table.Map X.F.Tone) : D := (X.gram x)⁻¹ʳ

theorem analytic_inverse : AnalyticAt ℝ (inverse X) X.base := by
  have hu : IsUnit (X.gram X.base) := X.gram_base.symm ▸ X.m.control.unit
  obtain ⟨v,hv⟩ := hu
  have hi : AnalyticAt ℝ Ring.inverse (X.gram X.base) := hv ▸ analyticAt_inverse v
  exact hi.comp X.gram_analytic

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem entry_bound (f : D) (i j : κ) : |Mark.Book.entry f.toLinearMap i j| ≤ ‖f‖ := by
  have h : ‖(Pi.single j 1 : κ → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases he : k = j <;> simp [he]
  change |f (Pi.single j 1) i| ≤ ‖f‖
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans ((f.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg f) h))

theorem inverse_bound :
    ∀ᶠ x in 𝓝 X.base, ∀ i j, |Mark.Book.entry (inverse X x).toLinearMap i j| ≤ ‖inverse X X.base‖+1 := by
  filter_upwards [(analytic_inverse X).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)]
    with x hx i j
  exact (entry_bound _ i j).trans hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
