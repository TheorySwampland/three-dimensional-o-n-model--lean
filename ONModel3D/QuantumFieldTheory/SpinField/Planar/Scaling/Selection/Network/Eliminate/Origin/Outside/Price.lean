module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Price.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The normalized deletion weight times a positive bounded reading
is a uniformly priced positive observable in the original lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Report Stress.Fixed.Construction.WallGate
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

private theorem prediction_positive {X : Observable} {s : ℕ}
    (hs : 0 < s) (hX : IsBoundedObservable X) (hx : ∀ σ, 0 ≤ X σ) :
    prediction X s = ∫ σ, X σ ∂(freeCube s).toMeasure := by
  rw [prediction_eq_integral hX.1]
  calc
    _ = ∫ σ, ∫ τ, X τ ∂wallKernel s σ ∂(freeCube s).toMeasure :=
      integral_congr_ae (.of_forall fun _ => abs_of_nonneg (integral_nonneg hx))
    _ = _ := wall_integral hs (hX.integrable _)

private theorem hole_eq_tilt (I : Finset Site) : holeWeight I = Door.tilt (incidentBonds I) := by
  funext σ
  simp only [holeWeight, Door.tilt, bondTilt_apply, bondValue_apply, Finset.mul_sum]

theorem priced {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ F : Observable,
      IsBoundedObservable F → DependsOn F (box (64*r+1) : Set Site) →
      (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
      let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
      IsBoundedObservable X ∧ DependsOn X (box (64*r+1) : Set Site) ∧
        (∀ σ, 0 ≤ X σ) ∧ prediction X (64*r+1) ≤ C := by
  obtain ⟨C,hC,hm⟩ := mass_bound hν Current.bounded_twist
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr F hF hf hu
  let s := 64*r+1
  let I := box ((64*r)/2)
  let D := incidentBonds I
  let b := Deletion.normalized ν (64*r)
  let X : Observable := fun σ => b σ * F σ
  have hI : neighborhood I ⊆ box s :=
    (Deletion.hole_inside (by omega : 0 < 64*r)).trans (Cut.box_subset (by omega))
  have hb : b = Door.factor ν D := by
    unfold b Deletion.normalized
    change (fun σ => holeWeight I σ / ∫ τ, holeWeight I τ ∂ν.toMeasure) = _
    rw [hole_eq_tilt]
    rfl
  have hb₀ : IsBoundedObservable b := by
    rw [hb]
    exact .of_continuous (Door.continuous_factor _ _)
  have hbs : DependsOn b (box s : Set Site) := by
    rw [hb]
    exact Door.factor_depends ν fun _ he => ⟨hI (endpoints_mem he).1, hI (endpoints_mem he).2⟩
  have hbp (σ : Ω) : 0 < b σ := by rw [hb]; exact Door.factor_pos _ _ _
  have hX : IsBoundedObservable X := hb₀.mul hF
  have hxs : DependsOn X (box s : Set Site) := fun _ _ h => congrArg₂ (· * ·) (hbs h) (hf h)
  have hxp (σ : Ω) : 0 ≤ X σ := mul_nonneg (hbp σ).le (hu σ).1
  refine ⟨hX,hxs,hxp,?_⟩
  change prediction X s ≤ C
  rw [prediction_positive (by dsimp only [s]; omega) hX hxp]
  calc
    _ ≤ ∫ σ, b σ ∂(freeCube s).toMeasure :=
      integral_mono (hX.integrable _) (hb₀.integrable _)
        (fun σ => mul_le_of_le_one_right (hbp σ).le (hu σ).2)
    _ ≤ _ := by
      rw [hb]
      change (∫ σ, Door.tilt D σ / Door.mass ν D ∂(freeCube s).toMeasure) ≤ C
      rw [integral_div]
      change Door.mass (freeCube s) D / Door.mass ν D ≤ C
      exact (div_le_iff₀ (Door.mass_pos ν D)).mpr (hm s (by dsimp only [s]; omega) I hI)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
