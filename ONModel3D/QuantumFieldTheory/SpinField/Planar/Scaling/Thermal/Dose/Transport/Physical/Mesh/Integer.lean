module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Window

/-! The logarithmic clock on a realization selects precisely its
reciprocal spacings. Conversely, on this mesh the physical size
agrees with the integer size at every index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh

open Critical MeasureTheory Filter
open Thermal.Exclusion.Wall.Separation (Window)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {a : ℕ → Spacing} {t : ℕ → ℝ}

theorem at_log (hr : Uniqueness.Realizes ν S p u Q)
    (he : ∀ i, (a i).val = (Real.exp (Real.log (u i)))⁻¹) :
    a = Window.mesh hr := by
  funext i
  apply Subtype.ext
  rw [he,Real.exp_log (Nat.cast_pos.mpr (hr.pos i))]
  rfl

theorem aligned (hr : Uniqueness.Realizes ν S p u Q)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (ha : a = Window.mesh hr)
    {U : Ultrafilter ℕ} : Tendsto (fun i => (u i:ℝ) / Real.exp (t i)) U (𝓝 1) := by
  subst a
  refine tendsto_const_nhds.congr fun i => ?_
  have hi : (u i:ℝ)⁻¹ = (Real.exp (t i))⁻¹ := he i
  rw [inv_injective hi,div_self (Real.exp_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh
end
