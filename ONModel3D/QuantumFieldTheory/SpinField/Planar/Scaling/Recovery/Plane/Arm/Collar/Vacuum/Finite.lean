module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Mix.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal

/-! Replacing the regularized posterior quotients by nearby functions of
the same side changes the square-root density by their mean-square errors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "weight" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D X Y : Finset α} {I : Type} [DecidableEq I] [Fintype I]

private def vec (f : Pat D → ℝ) : EuclideanSpace ℝ (Pat D) := WithLp.toLp 2 f

private theorem norm_vec (f : Pat D → ℝ) : ‖vec f‖ = √(∑ w, (f w)^2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [vec,Real.norm_eq_abs,sq_abs]

theorem vector_bound (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hd : Disjoint X Y) (f : Pat D → I) (hf : ∀ w v, rest Y w = rest Y v → f w = f v)
    {r : ℝ} (hr : 0 < r) (S : I → Pat D → ℝ) (hS : ∀ j, ∃ g : Pat (D \ X) → ℝ, ∀ w, S j w = g (rest X w)) :
    √(∑ w : Pat D, (√(weight μ w) - (√r)⁻¹ * (∑ j, (if f w = j then (1:ℝ) else 0) * S j w) *
      √(Law.splitWeight μ X Y w))^2) ≤
      √(defect μ hX hY f + r * Fintype.card I) + (√r)⁻¹ * ∑ j,
        √(∑ w : Pat D, weight μ w * (quotient r (posterior μ hX f j w)
          (posterior μ (union_subset hX hY) f j w) - S j w)^2) := by
  let hXY := union_subset hX hY
  let Q (j : I) (w : Pat D) := quotient r (posterior μ hX f j w) (posterior μ hXY f j w)
  let one (j : I) (w : Pat D) : ℝ := if f w = j then 1 else 0
  let R (w : Pat D) := (∑ j, one j w * √(posterior μ hX f j w / (posterior μ hXY f j w + r))) *
    √(Law.splitWeight μ X Y w)
  let E (j : I) (w : Pat D) := one j w * (Q j w - S j w) * √(Law.splitWeight μ X Y w)
  have hR (w : Pat D) : R w = (√r)⁻¹ * (∑ j, one j w * Q j w) * √(Law.splitWeight μ X Y w) := by
    dsimp only [R]
    rw [mul_sum]
    refine congrArg (· * _) (sum_congr rfl fun j _ => ?_)
    rw [quotient_eq hr (posterior_nonneg μ hX f j w) (posterior_le_one μ hX f j w)
      (posterior_nonneg μ hXY f j w) (posterior_le_one μ hXY f j w)]
    exact mul_left_comm _ _ _
  have hsplit : vec (fun w => √(weight μ w) - (√r)⁻¹ * (∑ j, one j w * S j w) *
      √(Law.splitWeight μ X Y w)) =
      vec (fun w => √(weight μ w) - R w) + ∑ j, (√r)⁻¹ • vec (E j) := by
    ext w
    simp only [vec,PiLp.add_apply,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
    rw [hR,← mul_sum]
    simp only [E,mul_sub,sub_mul,sum_sub_distrib,← sum_mul]
    ring
  have hE (j : I) : ‖vec (E j)‖ ≤ √(∑ w : Pat D, weight μ w * (Q j w - S j w)^2) := by
    rw [norm_vec]
    apply Real.sqrt_le_sqrt
    obtain ⟨g,hg⟩ := hS j
    let F (v : Pat D) : ℝ := if f v = j then 1 else 0
    let K (u : Pat (D \ X)) := (quotient r (Hole.Forecast.forecast μ hX F u)
      (Hole.Forecast.forecast μ hXY F
        (restrictBits (sdiff_subset_sdiff_right D subset_union_left) u)) - g u)^2
    have hK (w : Pat D) : (Q j w - S j w)^2 = K (rest X w) := by
      rw [hg]
      rfl
    simp only [hK]
    rw [← Law.marginal μ hX hY hd K]
    refine sum_le_sum fun w _ => ?_
    have h₁ : (one j w)^2 ≤ 1 := by
      dsimp only [one]
      split <;> norm_num
    calc
      _ = (one j w)^2 * (Law.splitWeight μ X Y w * K (rest X w)) := by
        dsimp only [E]
        rw [mul_pow,mul_pow,Real.sq_sqrt (Law.splitWeight_nonneg μ X Y w),hK]
        ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (Law.splitWeight_nonneg μ X Y w) (sq_nonneg _)) h₁
  have hfirst : ‖vec (fun w => √(weight μ w) - R w)‖ ≤
      √(defect μ hX hY f + r * Fintype.card I) := by
    rw [norm_vec]
    exact Real.sqrt_le_sqrt (regularized μ hX hY hd f hf hr)
  rw [← norm_vec (fun w => √(weight μ w) - (√r)⁻¹ * (∑ j, one j w * S j w) *
      √(Law.splitWeight μ X Y w)),hsplit]
  refine (norm_add_le _ _).trans (add_le_add hfirst ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg r))]
  exact mul_le_mul_of_nonneg_left (hE j) (inv_nonneg.mpr (Real.sqrt_nonneg r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
