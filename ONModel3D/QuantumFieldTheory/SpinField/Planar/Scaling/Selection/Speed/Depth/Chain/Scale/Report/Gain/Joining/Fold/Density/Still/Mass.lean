module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table

/-! The real charge of a stopped row and its marginal in a larger recording agree exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Real
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω I} {P : Kernel Ω J}
    {f : I → Direction} {g : J → Direction} {B ε H L M : ℝ} {k j n : ℕ}

theorem marginal (Q : Model Ω) (T : Kernel Ω I) (P : Kernel Ω J) (u : I → ℝ) :
    ∑ z, Q.charge (T.join P) z * u z.1 = ∑ i, Q.charge T i * u i := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,Q.left]

theorem recorded (Q : Model Ω) (T : Kernel Ω I) (P : Kernel Ω J)
    (f : I → Direction) (g : J → Direction) :
    Q.law (report T f * report P g) =
      ∑ z, C (Q.charge (T.join P) z) * ((Q.tilt (T.join P) z * g z.2) * f z.1) := by
  rw [report_mul,Q.measured]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
