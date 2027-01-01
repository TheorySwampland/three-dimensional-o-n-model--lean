module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Applied

/-! One price controls all masks and all endpoints inside the
half-radius. No endpoint is required to carry a measurable structure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Shield.Lattice
variable {A U : Type} [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSpace U]
  [MeasurableSingletonClass A] [MeasurableSingletonClass U]
  {m L t : ℕ} {D : Layout m} {j : Site} {ε η : ℝ}
  {μ : Weight D.region (D.State A U)}

def Control (D : Layout m) (μ : Weight D.region (D.State A U)) (L t : ℕ)
    (j : Site) (ε : ℝ) : Prop :=
  ∃ r σ, ∃ g : Scene D L 0 t r (Shield.Lattice.axis 1 j) σ, ∀ J F : Evidence (D.State A U),
    Single.Visible g J F → ∀ {Y : Type} (f : Draw D.region (D.State A U) → Y),
    (∀ x y, F.same x y →
      (∀ i : ↥D.region, dist (Shield.Lattice.axis 1 j) (loc m L 0 i.val) ≤ t/2 → x.1 i = y.1 i) →
      f x = f y) → Posterior.Priced μ J F f ε

theorem Control.mono (h : Control D μ L t j ε) (he : ε ≤ η) : Control D μ L t j η := by
  obtain ⟨r,σ,g,h⟩ := h
  refine ⟨r,σ,g,?_⟩
  intro J F hv Y f hf
  obtain ⟨Z,hz,hm,hc⟩ := h J F hv f hf
  exact ⟨Z,hz,hm.trans he,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
