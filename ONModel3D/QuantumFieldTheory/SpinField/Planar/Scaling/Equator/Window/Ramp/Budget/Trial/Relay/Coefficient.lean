module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Response
import Mathlib.Tactic.Ring

/-! The trial coefficient after radial truncation. Its error is charged
to a second moment under the same reference that defines the first harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A F : Finset Site}
  {G : SpinConfiguration 2 → SpinSpace 2}

/-- The vector-valued version of the radial cutoff, in the spin space. -/
def cropped (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) : SpinSpace 2 :=
  (max 1 (4 * ‖reading F a σ‖))⁻¹ • reading F a σ

theorem cropped_apply (F : Finset Site) (a : ℝ) (σ : SpinConfiguration 2) (i : Fin 2) :
    cropped F a σ i = clipped (reading F a σ) i := by
  rw [clipped, div_eq_inv_mul]
  rfl

theorem continuous_cropped (F : Finset Site) (a : ℝ) : Continuous (cropped F a) := by
  have h := continuous_reading F a
  have ht : Continuous fun σ => max 1 (4 * ‖reading F a σ‖) :=
    continuous_const.max (continuous_const.mul h.norm)
  exact (ht.inv₀ (fun σ => (zero_lt_one.trans_le (le_max_left _ _)).ne')).smul h

theorem covariant_reading (F : Finset Site) (a : ℝ) : Covariant (reading F a) := by
  intro U σ
  simp only [reading, map_sum, map_smul]
  rfl

theorem covariant_cropped (F : Finset Site) (a : ℝ) : Covariant (cropped F a) := by
  intro U σ
  rw [cropped, cropped, covariant_reading F a U, U.norm_map, map_smul]

theorem integral_local_wire (hν : ResamplesWindow β A ν) (hA : A ⊆ D)
    (hG : Continuous G) (he : Covariant G)
    (hl : ∀ σ τ, (∀ x ∈ A, σ x = τ x) → G σ = G τ) (i j : Fin 2) :
    (∫ σ, (G σ) j * wire β ν D A (read A σ) i ∂ν.toMeasure) =
      if i = j then alignedMean β D G else 0 := by
  let f (x : Pattern 2 A) := (G (fillRegion A XY.aligned x)) j
  have hf : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hG.comp (continuous_fill A XY.aligned))
  have e (σ : SpinConfiguration 2) : f (read A σ) = (G σ) j := by
    exact congrArg (fun u : SpinSpace 2 => u j) (hl _ _ fun x hx => by
      simp [fillRegion, hx, LayerBridge.Exterior.read])
  have ht := integral_wire hν hA hf i
  unfold base at ht
  erw [integral_map (continuous_read _).measurable.aemeasurable
    (hf.mul (continuous_wire β ν D A i)).aestronglyMeasurable] at ht
  simp only [Pi.mul_apply, e] at ht
  exact ht.trans (entry_eq β D hG he i j)

theorem reading_matrix (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (hF : F ⊆ A)
    (a : ℝ) (i j : Fin 2) :
    (∫ σ, reading F a σ j * wire β ν D A (read A σ) i ∂ν.toMeasure) =
      if i = j then alignedMean β D (reading F a) else 0 :=
  integral_local_wire hν hA (continuous_reading F a) (covariant_reading F a)
    (fun _ _ h => reading_congr (fun x hx => h x (hF hx)) _) i j

/-- Both trial coordinates use one scalar, independent of the reference. -/
def coefficient (β : ℝ) (D F : Finset Site) (a : ℝ) :=
  alignedMean β D (cropped F a)

theorem clipped_matrix (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (hF : F ⊆ A)
    (a : ℝ) (i j : Fin 2) :
    (∫ σ, clipped (reading F a σ) j * wire β ν D A (read A σ) i ∂ν.toMeasure) =
      if i = j then coefficient β D F a else 0 := by
  simp_rw [← cropped_apply]
  apply integral_local_wire hν hA (continuous_cropped F a) (covariant_cropped F a)
  intro σ τ h
  rw [cropped, cropped, reading_congr (F := F) (σ := σ) (τ := τ)
    (fun x hx => h x (hF hx))]

/-- The cost of clipping in the first coefficient is bounded by the
second moment under the original reference, even for a wired exterior. -/
theorem coefficient_error (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (hF : F ⊆ A)
    (a : ℝ) {B : ℝ} (hw : ∀ x, |wire β ν D A x 0| ≤ B) :
    |coefficient β D F a - alignedMean β D (reading F a)| ≤
      4 * B * ∫ σ, ‖reading F a σ‖ ^ 2 ∂ν.toMeasure := by
  have hw' := (continuous_wire β ν D A 0).comp (continuous_read A)
  have hu : Continuous fun σ => reading F a σ 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_reading F a)
  have hv := (continuous_clipped 0).comp (continuous_reading F a)
  have e := clipped_matrix hν hA hF a 0 0
  have e' := reading_matrix hν hA hF a 0 0
  rw [ite_eq_left rfl] at e e'
  rw [← e, ← e']
  erw [← integral_sub ((hv.mul hw').integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu.mul hw').integrable_of_hasCompactSupport (.of_compactSpace _)), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Continuous fun σ => 4 * B * ‖reading F a σ‖ ^ 2 :=
    continuous_const.mul ((continuous_reading F a).norm.pow 2)
  apply integral_mono (((hv.mul hw').sub (hu.mul hw')).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro σ
  change |clipped (reading F a σ) 0 * wire β ν D A (read A σ) 0 -
    reading F a σ 0 * wire β ν D A (read A σ) 0| ≤ _
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul (clip_error _ _) (hw _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
