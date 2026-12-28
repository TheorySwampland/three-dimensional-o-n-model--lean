module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Perimeter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Information

/-!
# Information bound for one pinned pattern

The two kernels retain the true sample and its noisy report. Their
conditional variation is exactly the local difference used by the
exploration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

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

/-- Conditional law of the tested center with the fourth ring given. -/
def ringLaw : Kernel X (Pattern 2 (tile c L v)) where
  toFun p := (pinned c L S hS (output S p) v J p.1).toMeasure.map (read (tile c L v))
  measurable' := by
    let D := ball c L v 3 \ region c L J
    exact measurable_image (P := fun p : X => updateLaw betaChi D p.1)
      ((specification 2 betaChi D).comap Prod.fst measurable_fst)
      (fun _ => rfl) hS (measurable_output hS) (F := fun _ => read (tile c L v))
      ((continuous_read _).measurable.comp measurable_snd)

instance ringLaw_markov : IsMarkovKernel (ringLaw c L S hS v J) :=
  ⟨fun p => image_probability (updateLaw betaChi (ball c L v 3 \ region c L J) p.1)
    hS (output S p) (continuous_read _).measurable⟩

/-- Conditional law without revealing the fourth ring. -/
def freeLaw : Kernel X (Pattern 2 (tile c L v)) where
  toFun p := (reference c L S hS (output S p) v J p.1).toMeasure.map (read (tile c L v))
  measurable' := by
    exact measurable_image (P := fun p : X => referencePrior c L v J p.1)
      ((baseline c L v J).comap (fun p : X => read (region c L J) p.1)
        ((continuous_read _).measurable.comp measurable_fst))
      (fun _ => rfl) hS (measurable_output hS) (F := fun _ => read (tile c L v))
      ((continuous_read _).measurable.comp measurable_snd)

instance freeLaw_markov : IsMarkovKernel (freeLaw c L S hS v J) :=
  ⟨fun p => image_probability (referencePrior c L v J p.1) hS (output S p)
    (continuous_read _).measurable⟩

def dataLaw (I : Type) [Fintype I] : Measure (SpinConfiguration 2 × (I × Fin 2 → ℝ)) :=
  (law (center c L v) (5 * width L)).toMeasure.prod (Grid.noise I)

instance dataLaw_probability (I : Type) [Fintype I] : IsProbabilityMeasure (dataLaw c L v I) := by
  unfold dataLaw
  infer_instance

def information : ℝ≥0∞ :=
  klDiv (dataLaw c L v I ⊗ₘ ringLaw c L S hS v J)
    (dataLaw c L v I ⊗ₘ freeLaw c L S hS v J)

def meanGap : ℝ :=
  ∫ p, localGap c L S hS (output S p) v J p.1 ∂dataLaw c L v I

theorem meanGap_le {d : ℝ} (hd : 0 ≤ d)
    (h : information c L S hS v J ≤ ENNReal.ofReal (d ^ 2 / 2)) :
    meanGap c L S hS v J ≤ d :=
  conditional_variation_le (κ := ringLaw c L S hS v J)
    (η := freeLaw c L S hS v J) (μ := dataLaw c L v I) hd h

theorem meanGap_square :
    ENNReal.ofReal (meanGap c L S hS v J ^ 2) ≤ 2 * information c L S hS v J :=
  Height.Distance.square_le (integral_nonneg fun _ => tvDist_nonneg)
    (fun _ => meanGap_le c L S hS v J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
