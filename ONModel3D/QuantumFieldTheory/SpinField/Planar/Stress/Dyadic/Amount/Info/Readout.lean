module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Image

/-!
# Joint measurability of the projected local kernels

The local test can be evaluated with a varying report, independent
noise and a varying true configuration. The reference still depends
only on the spins of the pinned blocks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) {I U : Type} [Fintype I] [MeasurableSpace U]
    {S : U → I × Fin 2 → Observable} {y : U → I × Fin 2 → ℝ}
    {z : U → SpinConfiguration 2}

theorem localGap_test (v : Site) (J : Finset Site)
    (hS : ∀ u i, Measurable (S u i))
    (hm : ∀ i, Measurable fun p : U × SpinConfiguration 2 => S p.1 i p.2)
    (hy : Measurable y) (hz : Measurable z) :
    Test (fun u => localGap c L (S u) (hS u) (y u) v J (z u)) 2 := by
  let D := ball c L v 3 \ region c L J
  let A := tile c L v
  let μ := fun u => updateLaw betaChi D (z u)
  let ν := fun u => referencePrior c L v J (z u)
  have ha := (continuous_read (N := 2) A).measurable
  let F : U → SpinConfiguration 2 → Pattern 2 A := fun _ => read A
  have hf : Measurable (Function.uncurry F) := ha.comp measurable_snd
  let κ : Kernel U (Pattern 2 A) :=
    ⟨fun u => Posterior.image (μ u) (S u) (y u) (F u),
      Height.Distance.image_measurable (P := μ) (F := F)
        ((specification 2 betaChi D).comap z hz) (fun _ => rfl) hm hy hf⟩
  let η : Kernel U (Pattern 2 A) :=
    ⟨fun u => Posterior.image (ν u) (S u) (y u) (F u),
      Height.Distance.image_measurable (P := ν) (F := F)
        ((baseline c L v J).comap (fun u => read (region c L J) (z u))
          ((continuous_read _).measurable.comp hz)) (fun _ => rfl) hm hy hf⟩
  have : IsMarkovKernel κ := ⟨fun u => image_probability (μ u) (hS u) (y u) ha⟩
  have : IsMarkovKernel η := ⟨fun u => image_probability (ν u) (hS u) (y u) ha⟩
  exact Gap.Report.variation_test κ η

theorem localGap_fixed (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site) :
    Test (localGap c L S hS y v J) 2 :=
  localGap_test c L (S := fun _ => S) (z := id) (y := fun _ => y)
    v J (fun _ => hS) (fun i => (hS i).comp measurable_snd)
    measurable_const measurable_id

theorem localGap_nonneg (S : I × Fin 2 → Observable) (hS : ∀ i, Measurable (S i))
    (y : I × Fin 2 → ℝ) (v : Site) (J : Finset Site) (σ : SpinConfiguration 2) :
    0 ≤ localGap c L S hS y v J σ := tvDist_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
