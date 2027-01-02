module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Vector

/-! The two velocities and the transported table share one price before
the stationary direction and the fine grid are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Residue (Expands)
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Acceleration.Start.Realization.Probe

variable {ι : Type} [Fintype ι] {π : E → ι → ℝ}
    {B B' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {f : (ι → ℝ) → F}

def PricedCurve (B B' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ)
    (f : (ι → ℝ) → F) (C : ℝ) (γ : ℝ → ι → ℝ) : Prop :=
  ∀ j : ℕ, ‖coeff 0 (velocity B γ) j‖ ≤ C^(j+1) ∧
    ‖coeff 0 (velocity B' γ) j‖ ≤ C^(j+1) ∧ ‖coeff 0 (f ∘ γ) j‖ ≤ C^(j+1)

theorem uniform_price (hB : AnalyticAt ℝ B 0) (hB' : AnalyticAt ℝ B' 0)
    (hf : AnalyticAt ℝ f 0) (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ v : E, ‖v‖ ≤ 1 →
      PricedCurve B B' f C (fun t : ℝ => π (t • v)) := by
  obtain ⟨K,hK,h⟩ := velocity_coeff hB hπ h₀
  obtain ⟨L,hL,g⟩ := velocity_coeff hB' hπ h₀
  obtain ⟨M,hM,k⟩ := ray_coeff (hf.comp_of_eq hπ h₀)
  refine ⟨max (max K L) M,hK.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro v hv j
  exact ⟨(h v hv j).trans (pow_le_pow_left₀ (zero_le_one.trans hK)
    ((le_max_left _ _).trans (le_max_left _ _)) _),
    (g v hv j).trans (pow_le_pow_left₀ (zero_le_one.trans hL)
      ((le_max_right _ _).trans (le_max_left _ _)) _),
    (k v hv j).trans (pow_le_pow_left₀ (zero_le_one.trans hM) (le_max_right _ _) _)⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
