module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Static.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan

/-! Use the selected prefix and its own pressure slope as the plan indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Static

open Filter
open Network Network.Flow
open Registration
open Pressure (Schedule Prefix Selected)
open Pressure.Grid.Orbit (Charge Budget coefficient)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {c D p δ γ σ : ℝ}
    {k b n : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

open Pressure.Grid.Actual (Plan)

variable {B : ℝ} (h : Common M b k n c D p δ γ σ B)

def Common.plan : Plan M h.resolution.b h.a.r h.P.C h.a.L where
  width := width M
  ha := width_nonneg M
  k := k
  c := c
  D := D
  p := p
  δ := δ
  γ := γ
  W₀ := price M n B
  Z := h.Z
  pad := h.pad
  budget := h.budget

theorem Common.cost :
    h.plan.W₀ = Pressure.Grid.Last.price h.resolution.N h.plan.ha B := rfl

theorem Common.count :
    h.a.N = 8*(2*(h.resolution.N:ℝ))^3 + h.plan.pad := h.selected.count

theorem Common.equal :
    h.a.b = h.resolution.b ∧ h.resolution.k = h.P.k ∧ h.a.d₀ = 2 ∧ h.a.σ = σ :=
  ⟨h.selected.scale,rfl,h.selected.degree,h.selected.rate⟩

end Coupling.Static

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
