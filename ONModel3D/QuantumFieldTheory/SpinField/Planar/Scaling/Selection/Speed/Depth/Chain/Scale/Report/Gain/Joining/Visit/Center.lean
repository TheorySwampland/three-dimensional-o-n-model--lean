module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line

/-! At degree zero every detector generator vanishes. Restriction
to the zero arc therefore identifies the center for all finite
patterns simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open Filter MeasureTheory Module Reference
open Chain.Scale Residue
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant scalar scalar_zero)
open scoped Topology Chain.Scale.Nearby

variable {A X ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel m A} {D : Detector A X} {b : Basis ι ℝ X} {q : Letters A}
    {c : Letter.Pattern A → ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}
    {P : Letter.Pattern A → MvPowerSeries ι ℝ}

omit [Nonempty A] in
theorem table_at_zero (e : Letter.Experiment K b D P q)
    (hc : ∀ x, 0 < c x) (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * P x) - scalar (fun z => Z z x) ∈
      forceIdeal (Letter.Experiment.drift K b D P)) :
    table b c Z 0 = entries q := by
  let u : ι → ℂ := 0
  have ha := Branch.line_local u
  have hz (i : ι) (j : ℕ) (hj : j ≤ 0) :
      PowerSeries.coeff j (Branch.line u (Letter.Experiment.drift K b D P i)) = 0 := by
    rw [Nat.eq_zero_of_le_zero hj,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Fixed.constant ha,e.drift_zero]
  funext S x
  let y : Letter.Pattern A := ⟨S,x⟩
  have ht := Extension.same_iff.mp (hI y) (Branch.line u) ha 0 hz
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Fixed.constant ha,Fixed.constant ha,complexSeries_constant,scalar_zero,
    map_mul,MvPowerSeries.constantCoeff_C,e.origin] at ht
  rw [table,map_zero]
  exact (div_eq_iff (hc y).ne').mpr
    ((Complex.ofReal_injective ht).symm.trans (mul_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
