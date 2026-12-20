module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Readout

/-! Recover the aligned angular integral from the two normalized sign
averages, os/vector/patch.md, lines 7–18 and 41. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Activation (Record)
open AxialComparison (signCount signCount_pos otherBlock)
open Amplitude (w mass mass_pos profile direction aligned fixed pattern
  alignedExterior inside updateSample continuous_updateSample)
open scoped unitInterval

variable {N : ℕ+} {i j : Fin N}

private theorem mean_mul_mass (β : ℝ) (D : Finset Site) (u : Site → ℝ)
    (G : Assignment D → ℝ) :
    mean β D u G * mass β D u = ∑ b, G b * w β u b := by
  simp only [mean, Amplitude.prob, Finset.sum_mul, mul_assoc,
    div_mul_cancel₀ _ (mass_pos β D u).ne']

private theorem angular_mul_aligned (β : ℝ) (D : Finset Site) (ρ : Site → ℝ)
    (t : ↥D → I) (F : C(↥D → Circle, ℝ)) :
    angular β D ρ ρ 0 t F * aligned β D ρ t =
      ∑ b : Assignment D, ∑ c : Assignment D, F (direction t b c) *
        (w β (profile ρ ρ t) b * w β (profile ρ 0 (otherBlock t)) c) := by
  rw [angular, aligned, Amplitude.density, ← mul_assoc, mean_mul_mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_right_comm, mean_mul_mass, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ac_rfl

private theorem integral_angular (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (F : C(↥D → Circle, ℝ)) :
    signCount (↥D) * (∫ z, F z * weight β D (fun x => (alignedExterior h U x).val)
      (Charge.joined (↥D) h (inside D U, z)) ∂XY.product (↥D)) =
    fixed β D U * ∫ t, angular β D (Amplitude.length U) (Amplitude.length U) 0 t F *
      aligned β D (Amplitude.length U) t ∂Amplitude.prior D := by
  have hw := Amplitude.continuous_circleWeight h β (alignedExterior h U) (inside D U)
  rw [Amplitude.integral_direction (F.continuous.fun_mul hw), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (∑ b, ∑ c, F (direction t b c) * weight β D (fun x => (alignedExterior h U x).val)
    (pattern h (inside D U) t b c)) = _
  simp only [angular_mul_aligned]
  simp only [Amplitude.weight_pattern, Amplitude.extend_inside, Amplitude.coordinate_aligned_first,
    Amplitude.coordinate_aligned_second, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem alignedMean_eq (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (U : Record i j) (F : C(↥D → Circle, ℝ)) :
    alignedMean β D (Amplitude.length U) F =
      (∫ z, F z * weight β D (fun x => (alignedExterior h U x).val)
        (Charge.joined (↥D) h (inside D U, z)) ∂XY.product (↥D)) /
      Amplitude.circleZ h β (alignedExterior h U) (inside D U) := by
  have hd := Amplitude.integral_fixed h (alignedExterior h U) (inside D U) β
    (F := fun _ => 1) continuous_const (G := fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, Amplitude.extend_inside, Amplitude.coordinate_aligned_first,
    Amplitude.coordinate_aligned_second] at hd
  rw [← mul_div_mul_left _ _ (signCount_pos (↥D)).ne', Amplitude.circleZ,
    integral_angular h β D U F, hd, mul_div_mul_left _ _ (show fixed β D U ≠ 0 from
      (Real.exp_pos _).ne')]
  exact integral_squareLaw β D (Amplitude.length U)
    ⟨_, continuous_angular β D (Amplitude.length U) (Amplitude.length U) 0 F⟩

theorem alignedMean_sample (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    {G : SpinConfiguration N → ℝ} (hG : Continuous G) :
    alignedMean β D (Amplitude.length U)
      ⟨G ∘ updateSample h (alignedExterior h U) (inside D U),
        hG.comp (continuous_updateSample h (alignedExterior h U) (inside D U))⟩ =
      Amplitude.regenerate h β D U (alignedExterior h U) G :=
  alignedMean_eq h β D U _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
