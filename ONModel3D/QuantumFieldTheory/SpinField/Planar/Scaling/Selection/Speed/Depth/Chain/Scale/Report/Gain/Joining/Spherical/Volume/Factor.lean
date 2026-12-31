module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Reach

/-! Near each chart point the conformal units are comparable. If comparability fails, the Euclidean distance alone controls the radial tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

theorem factor_or_tail (x y : Point 2) (h : radius (y-x) ≤ r) :
    unit x ≤ 4*unit y ∨ polar y ≤ 2*r := by
  have ht := dist_triangle (center y) (center x) (center 0)
  simp only [dist_center,sub_zero] at ht
  have hx : 0 ≤ radius x := Real.sqrt_nonneg _
  have hy : 0 ≤ radius y := Real.sqrt_nonneg _
  by_cases hc : radius y ≤ 2*radius x
  · left
    rw [unit,unit,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hy hc 2]
  by_cases hs : radius y ≤ 2
  · left
    rw [unit,unit,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (radius x),pow_le_pow_left₀ hy hs 2]
  right
  exact max_le (by linarith) (by linarith)

theorem scaled_distance (z : Space) (x y : Point 2) (h : unit x ≤ 4*unit y) :
    dist (chart z y) (chart z x) ≤ 4*unit y * radius (y-x) := by
  rw [chart_dist]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hy := unit_pos y
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  linarith only [mul_le_mul_of_nonneg_left h hy.le,sq_nonneg (unit y)]

theorem compare_reach [Nonempty ι] (z : Space)
    (ha : ∀ i, 0 < a i) (ht : ∀ i, a i ≤ unit (x i) * t i) (y : Point 2) :
    reach (chart z ∘ x) a (chart z y) ≤
      4*unit y * Network.Flow.reach x t (center y) ∨
      polar y ≤ 2 * Network.Flow.reach x t (center y) := by
  obtain ⟨i,hi⟩ := Network.Flow.reach_attained (z := x) (s := t) (center y)
  rw [hi,dist_center]
  rcases factor_or_tail (x i) y (le_max_left _ (t i)) with h|h
  · left
    refine (ciInf_le (Set.finite_range _).bddBelow i).trans (max_le ?_ ?_)
    · exact (scaled_distance z (x i) y h).trans
        (mul_le_mul_of_nonneg_left (le_max_left ..) (mul_nonneg (by norm_num) (unit_pos y).le))
    · have hp : 0 < t i := pos_of_mul_pos_right ((ha i).trans_le (ht i)) (unit_pos _).le
      exact (ht i).trans (mul_le_mul h (le_max_right ..) hp.le
        (mul_nonneg (by norm_num) (unit_pos y).le))
  exact Or.inr h

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
