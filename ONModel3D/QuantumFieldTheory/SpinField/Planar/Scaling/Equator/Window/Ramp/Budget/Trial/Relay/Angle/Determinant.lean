module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact transfer of the two-template determinant to the true
window channel, with its original marginal in every normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram

variable {β : ℝ} {C V D : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem scale_product (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    scale β μ D C XY.aligned y * scale β μ D C σ (aligned C) =
      scale β μ D C σ y * scale β μ D C XY.aligned (aligned C) := by
  unfold scale
  ring

theorem scale_conjugate (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    scale β μ D C (rotateConfig XY.spinConjugation σ) y = scale β μ D C σ y := by
  rw [scale, normal_rotate, scale]

private theorem aligned_mode (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (n : ℕ) :
    harmonic β μ (C ∪ V) C n =
      Gram.cosine (graph C V hβ).charge (graph C V hβ).coupling 1 (dipole V ^ n) /
        XY.partition (graph C V hβ).charge (graph C V hβ).coupling 1 := harmonic_eq hβ μ h n

private theorem determinant_union (hβ : 0 ≤ β) (hμ : Invariant β μ C)
    (h : Disjoint C V) (ht : 0 < harmonic β μ (C ∪ V) C 1)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    let W := C ∪ V
    0 ≤ defect β μ W C σ y ∧
      (harmonic β μ W C 1 * (2 * mode β μ W C 1 σ y -
        (model β μ W C (signal β μ W C σ) y - 1))) ^ 2 ≤
        4 * ground β μ W C σ y * harmonic β μ W C 2 * defect β μ W C σ y := by
  intro W
  have hc := ht
  rw [aligned_mode hβ μ h, pow_one] at hc
  have hp := (div_pos_iff_of_pos_right (XY.partition_pos _ _ _)).mp hc
  have hn := Gram.normalized (graph C V hβ).charge (graph C V hβ).nonneg
    (near C V y) (far C V σ) (dipole V)
    (scale_pos _ _ _ _ _ _) (scale_pos _ _ _ _ _ _) (scale_pos _ _ _ _ _ _)
    (scale_pos _ _ _ _ _ _) (scale_product β μ W C σ y) hp
  unfold W at *
  simp only [hμ.principal, defect, fraction, peak, aligned_mode hβ μ h, ground_formula hβ μ h,
    mode_eq hβ μ h, quadrature_eq hβ μ h, near_aligned, far_aligned, far_conjugate,
    scale_conjugate, one_mul, mul_one, pow_one, ← div_eq_mul_inv]
  exact hn

/-- The two-frequency determinant for the original window law, with
both the inner and the outer spin table still fixed. -/
theorem determinant (hβ : 0 ≤ β) (hμ : Invariant β μ C) (h : C ⊆ D)
    (ht : 0 < harmonic β μ D C 1) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    0 ≤ defect β μ D C σ y ∧
      (harmonic β μ D C 1 * (2 * mode β μ D C 1 σ y -
        (model β μ D C (signal β μ D C σ) y - 1))) ^ 2 ≤
        4 * ground β μ D C σ y * harmonic β μ D C 2 * defect β μ D C σ y := by
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  have he := determinant_union hβ hμ hd
    (by simpa only [Finset.union_sdiff_of_subset h] using ht) σ y
  simpa only [Finset.union_sdiff_of_subset h] using he

theorem fraction_le_one (hβ : 0 ≤ β) (hμ : Invariant β μ C)
    (hu : ResamplesWindow β C μ) (h : C ⊆ D)
    (ht : 0 < harmonic β μ D C 1) (σ : SpinConfiguration 2) :
    fraction β μ D C σ ≤ 1 := by
  have hn := integral_nonneg (μ := base μ C)
    (f := defect β μ D C σ) (fun y => (determinant hβ hμ h ht σ y).1)
  rw [defect_mean hu h] at hn
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
