module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! At the same real base point the complete row sums to the
vacuum and its magnetic colors are invariant under the orbit
projection. No symmetry of a chosen representative is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Finset
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Report (Step vacuum colors)
open Letter.Period.Magnetic.Initial
open Slot (Mass)
open scoped Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ}
    {m : ℕ} {S : Step F u Δ σ m (A × Tag.Bits) Θ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A × Tag.Bits → Mass F u} {U : Table.Map F.Tone → A × Tag.Bits → Mass F u}

theorem orbit (h : S.Branch (Orbit.project (bits ρ)) Y U) :
    (∑ a, U S.op.base a = vacuum F u S.η) ∧
      Mark.Orbit.project (colors Tag.mark (U S.op.base)) = colors Tag.mark (U S.op.base) := by
  obtain ⟨hv,hc⟩ := (Calibration.Stationary.total h).self_of_nhds
  exact ⟨hv,by rw [← Orbit.colors_project ρ,hc]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
