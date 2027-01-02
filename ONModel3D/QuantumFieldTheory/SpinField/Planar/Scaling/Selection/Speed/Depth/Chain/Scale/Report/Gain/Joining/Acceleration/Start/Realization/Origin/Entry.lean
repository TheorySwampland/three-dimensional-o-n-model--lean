module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate

/-! Extract the central real value of each measured jet. This calculation is independent of the higher coefficients retained in the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt)
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_zero)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction reduction_surjective constant_reduction)
open Network.Flow.Joint.Density (Actual Reading atPlace)
open scoped Classical Topology

variable {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hD : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet 0)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm 0))
  (Separated.evaluate (Nat.zero_le M) φ)

theorem real_constant (x : Jet ℂ 0) : top 0 x = (Jet.constant ℂ 0 x).re := by
  obtain ⟨v,rfl⟩ := reduction_surjective 0 x
  rw [top_reduction,constant_reduction,PowerSeries.coeff_zero_eq_constantCoeff_apply]

include hD

theorem read_constant (x : Separated.Quotient D M) :
    Jet.constant ℂ 0 (π₁ x) = (Separated.residue hD x : ℂ) := by
  obtain ⟨a,rfl⟩ := Separated.project_surjective D M x
  rw [Separated.residue_project]
  exact constant_project hD φ a

theorem read_mul (x : Separated.Quotient D M) (z : Jet ℂ 0) :
    top 0 (π₁ x * z) = Separated.residue hD x * top 0 z := by
  rw [real_constant,real_constant,map_mul,read_constant hD φ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem at_zero (f : (Fin d → ℝ) → ℝ) (z : Jet ℂ 0) :
    top 0 (π₁ (Letter.Period.Magnetic.Germ.sample D M f) * z) = f 0 * top 0 z := by
  rw [read_mul hD φ,Letter.Period.Magnetic.Germ.sample_zero D M hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Origin
end
