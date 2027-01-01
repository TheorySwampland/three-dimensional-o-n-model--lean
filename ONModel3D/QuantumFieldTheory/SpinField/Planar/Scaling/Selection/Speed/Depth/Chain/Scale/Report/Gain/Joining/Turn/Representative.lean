module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Force

/-! One graded representative works at every finite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Chain.Scale.Cap.Physical (force_sample)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (ChartPrint chart_print)

variable {κ : Type} {r : ℕ} {F : Frame κ} {o : F.Tables} {a : Gain F o}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {η : Wide}
    {Y : Family → MvPowerSeries (Fin r) ℝ}

theorem Gain.Extends.charts (h : a.Extends Z Y η)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) :
    ∃ x, (∀ M, ChartPrint a Z Y M η x) ∧
      ∀ i, Realizes Z (scaled F (a.raised Y) η.val i) (fun v => x v i) := by
  obtain ⟨x,hx,h₀,he⟩ := h
  exact ⟨x,fun M => chart_print hx h₀ (fun i => force_sample hz (he i) M),
    fun i => ⟨((Table.eval i).analyticAt _).comp hx,he i⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
