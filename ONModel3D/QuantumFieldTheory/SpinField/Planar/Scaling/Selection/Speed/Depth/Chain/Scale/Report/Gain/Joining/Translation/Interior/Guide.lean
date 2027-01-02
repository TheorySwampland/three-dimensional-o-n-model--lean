module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight

/-! Use analytic readings solely for central cylinders. The actual finite-volume law is compared at the requested real price and at each fixed Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology
open Real (exp)
open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}
    {s t : ℝ} {P : ℕ → Test A → ℂ → ℂ}

structure Guide (P : ℕ → Test A → ℂ → ℂ) (s : ℝ) : Prop where
  positive : 0 < s
  fixed : ∀ {V : Finset Site} {f : Test A}, Reads V f → ∃ M : ℝ, ∀ x : Site,
    ∀ᶠ m in atTop, DifferentiableOn ℂ (P m (f ∘ Reference.shift x)) (ball 0 s) ∧
      ∀ z ∈ sphere (0:ℂ) (s/2), ‖P m (f ∘ Reference.shift x) z‖ ≤ M
  sparse : ∀ p : ℕ, ∃ M C : ℝ, 0 ≤ M ∧ 0 < C ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ {V : Finset Site}, V ⊆ window n → V.card ≤ p → ∀ {f : Test A}, Reads V f →
    DifferentiableOn ℂ (P m f) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖P m f z‖ ≤ M * exp (C * ‖z‖ * m)
  close : ∀ p k : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ l ≥ m, ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet (P m f) r - jet (P l f) r| ≤ C * exp (-c*m)

structure Consistent (P : ℕ → Test A → ℂ → ℂ) (T : ℕ → Tilt A) (t : ℝ) : Prop where
  axis : ∀ {V : Finset Site} {f : Test A}, Reads V f →
    Tendsto (fun m => ((T m).mean ∅ f t).re - (P m f t).re) atTop (𝓝 0)
  close : ∀ p k : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet ((T m).mean ∅ f) r - jet (P m f) r| ≤ C * exp (-c*m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end
