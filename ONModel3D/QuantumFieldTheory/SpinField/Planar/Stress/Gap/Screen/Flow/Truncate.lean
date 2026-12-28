module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square

/-!
# Clipping the conditional current in two laws
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : ℝ}

theorem clip_sq (hD : 0 < D) (x : ℝ) : |Trim.clip D x|^2 ≤ x^2 := by
  by_cases h : D < |x|
  · rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Trim.clip_bound hD.le x).trans h.le) _
  obtain ⟨h₁, h₂⟩ := abs_le.mp (le_of_not_gt h)
  rw [Trim.clip, max_eq_right h₁, min_eq_right h₂, sq_abs]

theorem clip_difference (hD : 0 < D) (x : ℝ) :
    |x - Trim.clip D x| ≤ x^2 / D := by
  rw [Trim.clip_error hD.le, Trim.excess]
  by_cases h : D < |x|
  · simp only [ite_eq_left h, mul_one]
    rw [le_div_iff₀ hD, ← sq_abs x]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hD.le) hD.le).trans
      ((mul_le_mul_of_nonneg_left h.le (abs_nonneg _)).trans_eq (sq _).symm)
  simp only [ite_eq_right h, mul_zero, sub_zero]
  exact div_nonneg (sq_nonneg _) hD.le

theorem clip_prediction {r : ℕ} (hr : 0 < r) {X : Observable}
    (hx : Continuous X) (hs : DependsOn X (box r : Set Site)) (hD : 0 < D) :
    prediction (X - fun σ => Trim.clip D (gibbsAverage (box (r - 1)) X σ)) r ≤
      (∫ σ, (gibbsAverage (box (r-1)) X σ)^2 ∂(freeCube r).toMeasure) / D := by
  have hZ := update_continuous hx (box (r - 1))
  have hY := Trim.bounded_clip hD.le hZ.measurable
  have hl := wall_dependsOn hr hx.measurable hs
  rw [Trim.residual (.of_continuous hx) hY (fun _ _ h => congrArg (Trim.clip D) (hl h)),
    ← integral_div]
  have hc : Continuous (fun σ => Trim.clip D (gibbsAverage (box (r-1)) X σ)) :=
    continuous_const.min (continuous_const.max hZ)
  exact integral_mono ((hZ.sub hc).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hZ.pow 2).div_const D).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun _ => clip_difference hD _)

theorem Both.truncate (h : Both ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Clipped ν := by
  obtain ⟨B, hB, hb⟩ := h
  obtain ⟨C, hC, hw⟩ := WallGate.heatedPinning ht
  refine ⟨B + Real.sqrt B, by positivity, ?_, ?_⟩
  · filter_upwards [hb, eventually_gt_atTop 0] with r hr hpos i
    have hc := J_continuous r i
    refine (prediction_le_update (by positivity : 0 < 64*r) (by omega : 6*r ≤ 64*r)
      (.of_continuous hc)).trans (le_trans ?_ (le_add_of_nonneg_left hB.le))
    exact Real.le_sqrt_of_sq_le ((integral_abs_sq_le _ (update_continuous hc _)).trans
      ((hr i).2 _ (by omega)))
  intro ε he
  let D := C * B / ε
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with r hr hpos i
  let Z := gibbsAverage (box (6*r-1)) (J r i)
  let Y := fun σ => Trim.clip D (Z σ)
  have hs : DependsOn (J r i) (box (6*r) : Set Site) :=
    (J_dependsOn r i).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  have hx := J_continuous r i
  have hZ : Continuous Z := update_continuous hx _
  have hc : Continuous Y := continuous_const.min (continuous_const.max hZ)
  have hy : IsBoundedObservable Y := Trim.bounded_clip hD.le hZ.measurable
  have hy' : DependsOn Y (box (6*r) : Set Site) := by
    have hl := wall_dependsOn (by positivity) hx.measurable hs
    exact fun _ _ heq => congrArg (Trim.clip D)
      (hl (fun x h => heq x (Finset.sdiff_subset h)))
  refine ⟨Y, hy, hy', fun _ => Trim.clip_bound hD.le _, ?_, ?_⟩
  · refine le_trans ?_ (((hr i).1).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    exact integral_mono ((hc.abs.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hZ.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => clip_sq hD _)
  intro m hm
  have hr₀ : 0 < 6*r := by positivity
  refine (Shell.mirror_le_prediction_bounded hν hr₀ hC
    (hw betaChi Threshold.betaChi_pos.le le_rfl _ hr₀).1
    ((IsBoundedObservable.of_continuous hx).sub hy)
    (fun _ _ h => congrArg₂ (· - ·) (hs h) (hy' h)) (by omega : 8 * (6*r) < m)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((clip_prediction hr₀ hx hs hD).trans
    (div_le_div_of_nonneg_right ((hr i).2 _ le_rfl) hD.le)) hC.le).trans_eq ?_
  unfold D
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
