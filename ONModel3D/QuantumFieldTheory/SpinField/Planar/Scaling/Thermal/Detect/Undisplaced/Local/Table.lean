module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap

/-! Information carried by the finite tables of one block in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open scoped ProbabilityTheory ENNReal
open InformationTheory

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

local notation "X" => SpinConfiguration 2 × (I × Fin 2 → ℝ)

variable (β) in
/-- Conditional law of the tested center with the fourth ring given. -/
def ringLaw : Kernel X (Pattern 2 (tile c L v)) where
  toFun p := (pinned β c L S hS (output S p) v J p.1).toMeasure.map (LayerBridge.Exterior.read (tile c L v))
  measurable' := by
    let D := ball c L v 3 \ region c L J
    exact measurable_image (P := fun p : X => updateLaw β D p.1)
      ((specification 2 β D).comap Prod.fst measurable_fst)
      (fun _ => rfl) hS (measurable_output hS) (F := fun _ => LayerBridge.Exterior.read (tile c L v))
      ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_snd)

instance ringLaw_markov : IsMarkovKernel (ringLaw β c L S hS v J) :=
  ⟨fun p => image_probability (updateLaw β (ball c L v 3 \ region c L J) p.1)
    hS (output S p) (LayerBridge.Exterior.continuous_read _).measurable⟩

variable (β) in
/-- Conditional law without revealing the fourth ring. -/
def freeLaw : Kernel X (Pattern 2 (tile c L v)) where
  toFun p := (reference β c L S hS (output S p) v J p.1).toMeasure.map (LayerBridge.Exterior.read (tile c L v))
  measurable' := by
    exact measurable_image (P := fun p : X => referencePrior β c L v J p.1)
      ((baseline β c L v J).comap (fun p : X => LayerBridge.Exterior.read (region c L J) p.1)
        ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_fst))
      (fun _ => rfl) hS (measurable_output hS) (F := fun _ => LayerBridge.Exterior.read (tile c L v))
      ((LayerBridge.Exterior.continuous_read _).measurable.comp measurable_snd)

instance freeLaw_markov : IsMarkovKernel (freeLaw β c L S hS v J) :=
  ⟨fun p => image_probability (referencePrior β c L v J p.1) hS (output S p)
    (LayerBridge.Exterior.continuous_read _).measurable⟩

variable (β) in
def information : ℝ≥0∞ :=
  klDiv (dataLaw β c L v I ⊗ₘ ringLaw β c L S hS v J)
    (dataLaw β c L v I ⊗ₘ freeLaw β c L S hS v J)

theorem meanGap_le {d : ℝ} (hd : 0 ≤ d)
    (h : information β c L S hS v J ≤ ENNReal.ofReal (d ^ 2 / 2)) :
    meanGap β c L S hS v J ≤ d :=
  conditional_variation_le (κ := ringLaw β c L S hS v J)
    (η := freeLaw β c L S hS v J) (μ := dataLaw β c L v I) hd h

theorem meanGap_square :
    ENNReal.ofReal (meanGap β c L S hS v J ^ 2) ≤ 2 * information β c L S hS v J :=
  Height.Distance.square_le (integral_nonneg fun _ => tvDist_nonneg)
    (fun _ => meanGap_le c L S hS v J)

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

variable {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (ν : Grid.Law)
    (r : ℕ) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)
    (c : Site) (L : ℕ) (v : Site) (w : Point 2) (J : Finset Site)

variable (β) in
def keptInfo (x : Profile) : ℝ≥0∞ :=
  information β c L (kept N W ν r ω b j A x) (kept_measurable N W ν r ω b j A x) v J

variable {N W ν r ω b j A c L v w J}

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
