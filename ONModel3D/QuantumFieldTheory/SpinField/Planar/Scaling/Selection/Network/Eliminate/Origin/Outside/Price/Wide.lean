module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A larger window for the reading does not change the deletion
normalization or the uniform price. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Report Stress.Fixed.Construction.WallGate

local notation "Ω" => SpinConfiguration 2

private theorem hole_mass (ν : ProbabilityMeasure Ω) (I : Finset Site) :
    (∫ σ, holeWeight I σ ∂ν.toMeasure) = Door.mass ν (incidentBonds I) := by
  unfold Door.mass
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [holeWeight, Door.tilt, bondTilt_apply, bondValue_apply, Finset.mul_sum]

theorem priced_radius {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 64*r+1 ≤ s → ∀ F : Observable,
      IsBoundedObservable F → DependsOn F (box s : Set Site) →
      (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
      let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
      IsBoundedObservable X ∧ DependsOn X (box s : Set Site) ∧
        (∀ σ, 0 ≤ X σ) ∧ prediction X s ≤ C := by
  obtain ⟨C,hC,hm⟩ := mass_bound hν Current.bounded_twist
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr s hs F hF hf hu
  let I := box ((64*r)/2)
  let m := ∫ σ, holeWeight I σ ∂ν.toMeasure
  let b : Observable := fun σ => holeWeight I σ / m
  let X : Observable := b * F
  have hI : neighborhood I ⊆ box s :=
    (Deletion.hole_inside (by omega : 0 < 64*r)).trans (Cut.box_subset (by omega))
  have hbp (σ : Ω) : 0 ≤ b σ :=
    (div_pos (holeWeight_pos I σ) (integral_holeWeight_pos I ν)).le
  have hb : IsBoundedObservable b := .of_continuous ((holeWeight_continuous I).div_const _)
  have hbs : DependsOn b (box s : Set Site) :=
    fun _ _ h => congrArg (· / m) ((holeWeight_support I).mono (Finset.coe_subset.mpr hI) h)
  have hX : IsBoundedObservable X := hb.mul hF
  have hxs : DependsOn X (box s : Set Site) := fun _ _ h => congrArg₂ (· * ·) (hbs h) (hf h)
  have hxp (σ : Ω) : 0 ≤ X σ := mul_nonneg (hbp σ) (hu σ).1
  refine ⟨hX,hxs,hxp,?_⟩
  change prediction X s ≤ C
  rw [prediction_eq_integral hX.1]
  calc
    _ = ∫ σ, ∫ τ, X τ ∂wallKernel s σ ∂(freeCube s).toMeasure :=
      integral_congr_ae (.of_forall fun _ => abs_of_nonneg (integral_nonneg hxp))
    _ = ∫ σ, X σ ∂(freeCube s).toMeasure := wall_integral (by omega) (hX.integrable _)
    _ ≤ ∫ σ, b σ ∂(freeCube s).toMeasure :=
      integral_mono (hX.integrable _) (hb.integrable _)
        (fun σ => mul_le_of_le_one_right (hbp σ) (hu σ).2)
    _ ≤ _ := by
      unfold b m
      rw [integral_div, hole_mass, hole_mass]
      exact (div_le_iff₀ (Door.mass_pos ..)).mpr (hm s (by omega) I hI)

theorem priced_wide {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ F : Observable,
      IsBoundedObservable F → DependsOn F (box (128*r+1) : Set Site) →
      (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
      let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
      IsBoundedObservable X ∧ DependsOn X (box (128*r+1) : Set Site) ∧
        (∀ σ, 0 ≤ X σ) ∧ prediction X (128*r+1) ≤ C := by
  obtain ⟨C,hC,h⟩ := priced_radius hν
  exact ⟨C,hC,h.mono fun r hr => hr (128*r+1) (by omega)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
