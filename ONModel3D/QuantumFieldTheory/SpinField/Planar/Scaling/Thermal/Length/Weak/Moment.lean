module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! The squared norm of an interior spin sum is an admissible
nonnegative marginal test. Its free expectation is a sum of ordinary
responses, and it dominates the square of the mean in any positive tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory hiding average
open NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist

variable {I E α : Type} (S : Finset I)

/-- Sum of dot products of all ordered pairs in the observation window. -/
def square (z : I → Circle) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, XY.re (z i / z j)

theorem square_eq (z : I → Circle) :
    square S z = (∑ i ∈ S, XY.re (z i))^2 + (∑ i ∈ S, XY.im (z i))^2 := by
  simp only [square, XY.real_div, Finset.sum_add_distrib, sq]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem square_nonneg (z : I → Circle) : 0 ≤ square S z := by
  rw [square_eq]
  positivity

theorem square_continuous : Continuous (square S) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    XY.continuous_re.comp ((continuous_apply i).div' (continuous_apply j))

theorem square_depends (z w : I → Circle) (h : ∀ i ∈ S, z i = w i) :
    square S z = square S w :=
  Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [h i hi,h j hj]

variable [Fintype I] {W : (I → Circle) → ℝ}

private theorem average_sum (hW : Continuous W) (B : Finset α) (F : α → (I → Circle) → ℝ)
    (hf : ∀ i, Continuous (F i)) :
    (∑ i ∈ B, average W (F i)) = average W (fun z => ∑ i ∈ B, F i z) := by
  simp only [average, ← Finset.sum_div, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ =>
    ((hf i).fun_mul hW).integrable_of_hasCompactSupport (.of_compactSpace _))]

theorem free_square [Fintype E] (g : Bridge.Graph I E) :
    average (XY.angleWeight g.charge g.coupling 1) (square S) =
      ∑ i ∈ S, ∑ j ∈ S, response g 1 i j := by
  let W := XY.angleWeight g.charge g.coupling 1
  let F (i j : I) (z : I → Circle) := XY.re (z i / z j)
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hf (i j : I) : Continuous (F i j) :=
    XY.continuous_re.comp ((continuous_apply i).div' (continuous_apply j))
  have he (i j : I) : response g 1 i j = average W (F i j) := by
    rw [response_one]
    rfl
  simp_rw [he, fun i => average_sum hw S (F i) (hf i)]
  exact (average_sum hw S _ (fun i => continuous_finsetSum _ (fun j _ => hf i j))).symm

theorem square_lower (hW : Continuous W) (hp : ∀ z, 0 < W z) :
    (∑ i ∈ S, average W (fun z => XY.re (z i)))^2 ≤ average W (square S) := by
  let F (z : I → Circle) := ∑ i ∈ S, XY.re (z i)
  have hf : Continuous F := continuous_finsetSum _ fun i _ =>
    XY.continuous_re.comp (continuous_apply i)
  let a := average W F
  have hZ : 0 < ∫ z, W z ∂XY.product I := total_pos hW hp
  have ha : (∫ z, F z * W z ∂XY.product I) = a * ∫ z, W z ∂XY.product I :=
    (div_mul_cancel₀ _ hZ.ne').symm
  have h₀ (z : I → Circle) : 2*a * (F z * W z) - a^2 * W z ≤ square S z * W z := by
    rw [← mul_assoc, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (hp z).le
    rw [square_eq]
    exact le_trans (show 2*a * F z - a^2 ≤ (F z)^2 by nlinarith only [sq_nonneg (F z-a)])
      (le_add_of_nonneg_right (sq_nonneg _))
  have hu := ((hf.fun_mul hW).integrable_of_hasCompactSupport
    (μ := XY.product I) (.of_compactSpace _)).const_mul (2*a)
  have hv := (hW.integrable_of_hasCompactSupport
    (μ := XY.product I) (.of_compactSpace _)).const_mul (a^2)
  have hh := integral_mono (hu.sub hv)
    (((square_continuous S).fun_mul hW).integrable_of_hasCompactSupport (.of_compactSpace _)) h₀
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hu hv, integral_const_mul, integral_const_mul, ha] at hh
  rw [average_sum hW S (fun i z => XY.re (z i))
    (fun i => XY.continuous_re.comp (continuous_apply i))]
  change a^2 ≤ (∫ z, square S z * W z ∂XY.product I) / ∫ z, W z ∂XY.product I
  rw [le_div_iff₀ hZ]
  exact le_trans (le_of_eq (by ring)) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
