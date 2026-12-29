module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Project
import Mathlib.Tactic.Ring

/-! The replacement of a rank-one operator depends only on the mass
of each ring and exterior slice, even with further exterior coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {X Y U V Z I J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
    {p : Matrix ((X × U) × (Y × V)) Z ℝ}

omit [Fintype U] [Fintype V] [Fintype Z] [DecidableEq U] [DecidableEq V]
    [DecidableEq X] [DecidableEq Y] in
theorem sqrt_ringWeight_mul_sliceAmplitude (hp : ∀ w z, 0 ≤ p w z)
    (u : U) (v : V) (z : Z) (x : X) (y : Y) :
    Real.sqrt (ringWeight p u v z) * sliceAmplitude p u v z (x,y) =
      Real.sqrt (p ((x,u),(y,v)) z) := by
  rw [sliceAmplitude,← Real.sqrt_mul (ringWeight_nonneg hp u v z)]
  by_cases h : ringWeight p u v z = 0
  · have hle : p ((x,u),(y,v)) z ≤ ringWeight p u v z :=
      (single_le_sum (fun y' _ => hp ((x,u),(y',v)) z) (mem_univ y)).trans
        (single_le_sum (fun x' _ => sum_nonneg fun y' _ => hp ((x',u),(y',v)) z) (mem_univ x))
    rw [h,zero_mul,le_antisymm (hle.trans_eq h) (hp _ _)]
  rw [mul_comm,div_mul_cancel₀ _ h]

variable [Fintype I] [Fintype J] {W : Type*} [Fintype W]

theorem sliceProject_extension_sq_le (hp : ∀ w z, 0 ≤ p w z)
    (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (u : U) (v : V) (z : Z) (ψ : W → EuclideanSpace ℂ (X × Y))
    (hψ : ∀ x y, ∑ w, ‖ψ w (x,y)‖ ^ 2 = p ((x,u),(y,v)) z) :
    (∑ w, ‖toEuclideanCLM (𝕜 := ℂ) (n := X × Y)
      (sliceProject p u v z - pairedProject p a b r u v z) (ψ w)‖ ^ 2) ≤
      4 * ∑ x, ∑ y, (Real.sqrt (p ((x,u),(y,v)) z) -
        Real.sqrt (ringWeight p u v z) * pairedAmplitude p a b r u v z x y)^2 := by
  let f := sliceAmplitude p u v z
  let g (w : X × Y) := pairedAmplitude p a b r u v z w.1 w.2
  let θ := ringWeight p u v z
  let K := toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (realOuter f - realOuter g)
  let d := ‖amplitudeVector f - amplitudeVector g‖
  have hK : ‖K‖ ≤ 2*d := by
    rw [show K = toEuclideanCLM (𝕜 := ℂ) (n := X × Y) (realOuter f - realOuter g) from rfl,
      l2_opNorm_toEuclideanCLM]
    exact norm_realOuter_sub_le (sliceAmplitude_norm_le hp u v z)
      (pairedAmplitudeVector_norm_le hp a b hr u v z)
  have hnorm : (∑ w, ‖ψ w‖^2) = θ := by
    simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => hψ x y
  have hdist : θ * d^2 =
      ∑ x, ∑ y, (Real.sqrt (p ((x,u),(y,v)) z) -
        Real.sqrt θ * g (x,y))^2 := by
    change θ * ‖amplitudeVector f - amplitudeVector g‖^2 = _
    rw [amplitudeVector_sub,amplitudeVector_norm_sq,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    calc
      _ = (Real.sqrt θ)^2 * (f (x,y) - g (x,y))^2 := by
        rw [Real.sq_sqrt (ringWeight_nonneg hp u v z)]
      _ = _ := by
        rw [← mul_pow,mul_sub,sqrt_ringWeight_mul_sliceAmplitude hp u v z x y]
  change (∑ w, ‖K (ψ w)‖^2) ≤ 4 * _
  calc
    _ ≤ ∑ w, (2*d * ‖ψ w‖)^2 := by
      refine sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (K.le_opNorm (ψ w)).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    _ = 4 * (θ * d^2) := by
      simp only [mul_pow,← mul_sum,hnorm]
      ring
    _ = _ := by rw [hdist]

theorem pairedProject_extension_error (hp : ∀ w z, 0 ≤ p w z)
    (ht : ∑ z, ∑ w, p w z = 1) (a : X × U → I) (b : Y × V → J) {r : ℝ} (hr : 0 < r)
    (ψ : U → V → Z → W → EuclideanSpace ℂ (X × Y))
    (hψ : ∀ u v z x y, ∑ w, ‖ψ u v z w (x,y)‖ ^ 2 = p ((x,u),(y,v)) z) :
    (∑ z, ∑ u, ∑ v, ∑ w, ‖toEuclideanCLM (𝕜 := ℂ) (n := X × Y)
      (sliceProject p u v z - pairedProject p a b r u v z) (ψ u v z w)‖ ^ 2) ≤
      4 * (Label.leftError a p + Label.rightError b p + r * (Fintype.card I + Fintype.card J)) := by
  have h := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ =>
      sliceProject_extension_sq_le hp a b hr u v z (ψ u v z) (hψ u v z)
  simp only [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pairedAmplitude_error hp ht a b hr) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
