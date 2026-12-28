module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Trim

/-!
# High levels of a wall prediction on a free cube

The prediction on a distant wall exceeds a multiple of the initial
prediction only on a small set. The remaining mass decays with a power
of the radius which is larger than two. The estimate is made on the free
cube itself.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (WallLoss punctured)
open Stress.Fixed.Gap.Report (trim trim_le trim_bounded trim_support)
open scoped Topology

variable {t s : ℕ} {X : Observable} {a C D d M : ℝ}

/-- One radius. The hole has radius 4 t inside the free cube of the wall. -/
theorem trim_free (ht : 0 < t) (hs : 8 * t < s) (hC : 0 < C)
    (hc : Cost betaChi (box (4 * t)) (box t) (cubeWall (4 * t)) C)
    (ha : Cost betaChi (box (4 * s) \ box (4 * t)) (box (4 * s) \ box (8 * t))
      (cubeWall (4 * t + 1)) C)
    (hl : WallLoss (freeCube s) (punctured t (4 * s)) s D d)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site))
    (hM : 2 * (C * C * prediction X t) * D ≤ M) :
    (∫ σ, |gibbsAverage (box (s - 1)) X σ - trim (gibbsAverage (box (s - 1)) X) M σ|
      ∂(freeCube s).toMeasure) ≤ 2 * (C * C * prediction X t) * d := by
  let Y := gibbsAverage (box (s - 1)) X
  let F : Observable := fun σ => if |Y σ| ≤ M then 0 else 1
  have hY : IsBoundedObservable Y := hX.gibbsAverage _
  have hy : DependsOn Y (cubeWall s : Set Site) :=
    wall_dependsOn (by omega) hX.1 (dependsOn_box_mono (by omega) hx)
  have hv (σ) : F σ = 0 ∨ F σ = 1 := by dsimp only [F]; split <;> simp
  have hF : IsBoundedObservable F := by
    refine ⟨Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hY.1)
      measurable_const) measurable_const measurable_const, 1, fun σ => ?_⟩
    rcases hv σ with h | h <;> simp [h]
  have hf : DependsOn F (cubeWall s : Set Site) := by
    intro σ τ h
    simp only [F, hy h]
  have hu (σ) : |F σ| = F σ := by rcases hv σ with h | h <;> simp [h]
  have he (σ) : |Y σ - trim Y M σ| = |Y σ| * F σ := by
    dsimp only [trim, F]
    split <;> simp
  have hb : IsBoundedObservable (fun σ => |Y σ|) := by
    obtain ⟨B, hB⟩ := hY.2
    exact ⟨continuous_abs.measurable.comp hY.1, B, fun σ => (abs_abs _).le.trans (hB σ)⟩
  have hp : 0 ≤ C * C * prediction X t := mul_nonneg (mul_pos hC hC).le (prediction_nonneg X t)
  have h₁ := prediction_outer ht hs hC hC hc ha hX hx hF hf
  simp_rw [hu] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hl F hF.1 hf hv) hp)
  have h₃ : 2 * (C * C * prediction X t) * D * (∫ σ, F σ ∂(freeCube s).toMeasure) ≤
      ∫ σ, |Y σ| * F σ ∂(freeCube s).toMeasure := by
    rw [← integral_const_mul]
    refine integral_mono ((hF.integrable _).const_mul _) ((hb.mul hF).integrable _) ?_
    intro σ
    dsimp only [F]
    split
    · simp
    · exact mul_le_mul_of_nonneg_right (hM.trans (le_of_not_ge (by assumption))) zero_le_one
  change (∫ σ, |Y σ - trim Y M σ| ∂(freeCube s).toMeasure) ≤ _
  simp_rw [he]
  dsimp only [Y] at h₂ h₃ ⊢
  linarith only [h₂, h₃]

/-- Cutting the prediction on the wall of radius s at height C times the
initial prediction leaves an error with exponent a. -/
def Cuts (a C : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 512 * t ≤ s → ∀ X : Observable, IsBoundedObservable X →
    DependsOn X (box t : Set Site) →
      prediction (X - trim (gibbsAverage (box (s - 1)) X) (C * prediction X t)) s ≤
        C * ((t : ℝ) / s) ^ a * prediction X t

/-- The exponent is above two. -/
theorem cuts (ht : BoundedTwist) : ∃ a C : ℝ, 2 < a ∧ 0 < C ∧ Cuts a C := by
  obtain ⟨a, ha, hb⟩ := Gap.Arm.Band.jointAll.bounds ht
  obtain ⟨D, hD, hd⟩ := hb.innerLoss ht
  obtain ⟨A, hA, hc⟩ := heatedPinning ht
  let C := max (2 * (A * A) * D) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [hd, eventually_gt_atTop 0] with t h ht' s hs X hX hx
  obtain ⟨h₁, h₂⟩ := hc betaChi Threshold.betaChi_pos.le le_rfl t ht'
  have hp := prediction_nonneg X t
  have hY : IsBoundedObservable (gibbsAverage (box (s - 1)) X) := hX.gibbsAverage _
  have hy : DependsOn (gibbsAverage (box (s - 1)) X) (cubeWall s : Set Site) :=
    wall_dependsOn (by omega) hX.1 (dependsOn_box_mono (by omega) hx)
  have hM : 0 ≤ C * prediction X t := mul_nonneg hC.le hp
  have hle : 2 * (A * A) * D * prediction X t ≤ C * prediction X t :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  rw [Trim.residual hX (trim_bounded hY hM) (trim_support hy _)]
  refine (trim_free (D := D) ht' (by omega) hA h₁ (h₂ (4 * s) (by omega))
    (h s hs (4 * s) le_rfl) hX hx ((le_of_eq (by ring)).trans hle)).trans ?_
  have hr : 0 ≤ ((t : ℝ) / s) ^ a := by positivity
  calc
    _ = 2 * (A * A) * D * prediction X t * ((t : ℝ) / s) ^ a := by ring
    _ ≤ C * prediction X t * ((t : ℝ) / s) ^ a := mul_le_mul_of_nonneg_right hle hr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
