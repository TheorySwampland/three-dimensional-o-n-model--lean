module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Linear

/-!
# Control of the full tensor by the two cubic orbit bounds

The entrywise unit bound makes the estimate uniform in the polarization.
The two measurements can use the same width and the same lattice mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


/-- All symmetric polarizations with entries in the unit interval in absolute value. -/
def UnitTest (A : Tensor) : Prop :=
  A.IsSymm ∧ ∀ i j, |A i j| ≤ 1

theorem weight_le {A : Tensor} (ha : UnitTest A) (c : Part) :
    (∑ k, |orbitWeight A c k|) ≤ 6 := by
  calc
    _ ≤ ∑ _ : Fin 3, (2 : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      cases c
      · simp only [orbitWeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h₁ := ha.2 (axes k).1 (axes k).1
        have h₂ := ha.2 (axes k).2 (axes k).2
        linarith only [abs_sub (A (axes k).1 (axes k).1) (A (axes k).2 (axes k).2), h₁, h₂]
      · simp only [orbitWeight, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_of_le_one_right (by norm_num) (ha.2 _ _)
    _ = _ := by norm_num

theorem component_bound (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    {A : Tensor} (ha : UnitTest A) (c : Part) (k : ℕ) :
    prediction (template Δ B z R (component A c)) k ≤
      6 * prediction (template Δ B z R (polarization c)) k := by
  rw [template_component_orbit _ _ _ _ A ha.1 c]
  exact (prediction_orbitSum_le (template_bounded _ _ _ _ _) A c k).trans
    (mul_le_mul_of_nonneg_right (weight_le ha c) (prediction_nonneg _ _))

theorem cube (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      16 * R.val ≤ k → k ≤ L * (16 * R.val) → ∀ A : Tensor, UnitTest A →
        (k : ℝ)^3 * prediction (template Δ B z R A) k ≤ C := by
  obtain ⟨D, hD, hd⟩ := magnetic_cube (B := B) hν hS h ht .diagonal
  obtain ⟨E, hE, he⟩ := magnetic_cube (B := B) hν hS h ht .shear
  refine ⟨6 * (D + E) + 1, by positivity, fun L => ?_⟩
  filter_upwards [hd L, he L] with R h₁ h₂ k hk hk' A ha
  have heq : template Δ B z R A = template Δ B z R (component A .diagonal) +
      template Δ B z R (component A .shear) := by
    rw [← (template_linear _ _ _ _).map_add]
    simp only [component, add_sub_cancel]
  have hw := (prediction_add_le (template_bounded Δ B z R (component A .diagonal))
    (template_bounded Δ B z R (component A .shear)) k).trans
      (add_le_add (component_bound _ _ _ _ ha .diagonal k) (component_bound _ _ _ _ ha .shear k))
  rw [heq]
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  linarith only [h₁ k hk hk', h₂ k hk hk']

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
