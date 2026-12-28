module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Resampling two separated finite regions

Within a larger Gibbs update the two smaller updates may be made
successively. If an entire neighborhood of the first is disjoint
from the second, both original observations are thereby replaced
by their conditional means.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

variable {D E Ω : Finset Site} {X Y : Observable}

private theorem multiply (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : ∀ σ η, Y (fillRegion D σ η) = Y σ) :
    gibbsAverage D (fun σ => X σ * Y σ) = fun σ => gibbsAverage D X σ * Y σ := by
  funext σ
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.mul hY).1,
    ← integral_patternLaw, he, integral_mul_const]

theorem separate (hd : D ⊆ Ω) (he : E ⊆ Ω) (h : Disjoint (neighborhood D) E)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : DependsOn X (D : Set Site)) (hy : DependsOn Y (E : Set Site)) :
    gibbsAverage Ω (fun σ => X σ * Y σ) =
      gibbsAverage Ω (fun σ => gibbsAverage D X σ * gibbsAverage E Y σ) := by
  have hy' (σ : SpinConfiguration 2) (η : Pattern 2 D) : Y (fillRegion D σ η) = Y σ := by
    apply hy
    intro y yy
    have hn : y ∉ D := fun hd' => Finset.disjoint_left.mp h (subset_neighborhood _ hd') yy
    simp only [fillRegion, dite_eq_right hn]
  have hx' (σ : SpinConfiguration 2) (η : Pattern 2 E) :
      gibbsAverage D X (fillRegion E σ η) = gibbsAverage D X σ := by
    apply gibbsAverage_dependsOn hX.1 hx
    intro x xx
    have hxd : x ∈ neighborhood D :=
      (Finset.mem_union.mp (Finset.mem_sdiff.mp xx).1).elim (fun hx => subset_neighborhood D hx) id
    simp only [fillRegion, dite_eq_right (Finset.disjoint_left.mp h hxd)]
  have hu := hX.gibbsAverage D
  rw [← gibbsAverage_tower hd (hX.mul hY), multiply hX hY hy']
  simp_rw [mul_comm (gibbsAverage D X _)]
  rw [← gibbsAverage_tower he (hY.mul hu), multiply hY hu hx']

theorem center (x : Site) (r : ℕ) : x ∈ move x (box r) := by
  simpa using (mem_move x _).mpr (mem_box_norm.mpr (show ‖(0 : Site)‖ ≤ (r : ℝ) by simp))

theorem two (hd : D ⊆ Ω) (he : E ⊆ Ω) (h : Disjoint (neighborhood D) E)
    (hx : x ∈ D) {y : Site} (hy : y ∈ E) (i j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage Ω (fun τ => (τ x).val i * (τ y).val j) σ| ≤
      arm betaChi D x * arm betaChi E y := by
  have hX := coordinate_bounded x i
  have hY := coordinate_bounded y j
  rw [separate hd he h hX hY (fun _ _ hz => by rw [hz _ hx])
    (fun _ _ hz => by rw [hz _ hy])]
  rw [gibbsAverage]
  have hi := ((hX.gibbsAverage D).mul (hY.gibbsAverage E)).integrable (updateLaw betaChi Ω σ)
  refine abs_integral_le_integral_abs.trans ?_
  have hp := arm_nonneg NonGaussian.Threshold.betaChi_pos.le hx
  have hm := integral_mono hi.abs (integrable_const (arm betaChi D x * arm betaChi E y))
    (fun τ => by
      rw [abs_mul]
      exact mul_le_mul (single hx i τ) (single hy j τ) (abs_nonneg _) hp)
  simpa only [integral_const, probReal_univ, one_smul] using hm

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
