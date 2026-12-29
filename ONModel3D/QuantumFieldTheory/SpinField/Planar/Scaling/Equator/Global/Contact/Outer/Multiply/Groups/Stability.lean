module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Swap
import Mathlib.Tactic.Ring

/-! One-sided redraws are stable in the total absolute error,
including when a label has zero mass. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Finset Redraw

private theorem sum_normalized_le_one {U : Type} (s : Finset U) (m : U → ℝ) :
    (∑ x ∈ s, m x / (∑ y ∈ s, m y)) ≤ 1 := by
  simp only [div_eq_mul_inv,← sum_mul]
  exact div_self_le_one _

private theorem total_mul_normalized {U : Type} (s : Finset U) {m : U → ℝ}
    (hm : ∀ x, 0 ≤ m x) {x : U} (hx : x ∈ s) :
    (∑ y ∈ s, m y) * (m x / (∑ y ∈ s, m y)) = m x := by
  by_cases h : (∑ y ∈ s, m y) = 0
  · have hx₀ : m x = 0 := ((single_le_sum (fun y _ => hm y) hx).trans_eq h).antisymm (hm x)
    rw [h,hx₀,zero_mul]
  exact mul_div_cancel₀ _ h

private theorem normalized_error {U : Type} (s : Finset U) {m n : U → ℝ}
    (hm : ∀ x, 0 ≤ m x) (hn : ∀ x, 0 ≤ n x) :
    (∑ y ∈ s, n y) * (∑ x ∈ s, |m x / (∑ y ∈ s, m y) - n x / (∑ y ∈ s, n y)|) ≤
      2 * ∑ x ∈ s, |m x - n x| := by
  let M := ∑ y ∈ s, m y
  let N := ∑ y ∈ s, n y
  let u (x : U) := m x / M
  let v (x : U) := n x / N
  have hM : 0 ≤ M := sum_nonneg fun x _ => hm x
  have hN : 0 ≤ N := sum_nonneg fun x _ => hn x
  have he (x : U) (hx : x ∈ s) : N * (u x - v x) = (m x - n x) + (N-M) * u x := by
    have h₁ : M * u x = m x := total_mul_normalized s hm hx
    have h₂ : N * v x = n x := total_mul_normalized s hn hx
    rw [← h₁,← h₂]
    ring
  have hsum : |N-M| ≤ ∑ x ∈ s, |m x - n x| := by
    rw [abs_sub_comm]
    change |(∑ x ∈ s, m x) - ∑ x ∈ s, n x| ≤ _
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  change N * (∑ x ∈ s, |u x - v x|) ≤ _
  calc
    _ ≤ ∑ x ∈ s, (|m x - n x| + |N-M| * u x) := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      calc
        _ = |N * (u x - v x)| := by rw [abs_mul,abs_of_nonneg hN]
        _ = |(m x - n x) + (N-M) * u x| := congrArg abs (he x hx)
        _ ≤ _ := (abs_add_le _ _).trans_eq (by
          rw [abs_mul,abs_of_nonneg (show 0 ≤ u x from div_nonneg (hm x) hM)])
    _ = (∑ x ∈ s, |m x - n x|) + |N-M| * (∑ x ∈ s, u x) := by
      simp only [sum_add_distrib,← mul_sum]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl
        ((mul_le_of_le_one_right (abs_nonneg _) (sum_normalized_le_one s m)).trans hsum)

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq K]

omit [Fintype U] in
private theorem fiber_redraw_error (s : Finset U) {p q : U × V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    let m (p : U × V → ℝ) (x : U) := ∑ y, p (x,y)
    let c (p : U × V → ℝ) (y : V) := ∑ x ∈ s, p (x,y)
    (∑ x ∈ s, ∑ y, |m p x / (∑ z ∈ s, m p z) * c p y -
      m q x / (∑ z ∈ s, m q z) * c q y|) ≤ 3 * ∑ x ∈ s, ∑ y, |p (x,y) - q (x,y)| := by
  let m (p : U × V → ℝ) (x : U) := ∑ y, p (x,y)
  let c (p : U × V → ℝ) (y : V) := ∑ x ∈ s, p (x,y)
  let u (x : U) := m p x / (∑ z ∈ s, m p z)
  let v (x : U) := m q x / (∑ z ∈ s, m q z)
  have hm (x : U) : 0 ≤ m p x := sum_nonneg fun _ _ => hp _
  have hn (x : U) : 0 ≤ m q x := sum_nonneg fun _ _ => hq _
  have hu (x : U) : 0 ≤ u x := div_nonneg (hm x) (sum_nonneg fun _ _ => hm _)
  have hc (y : V) : 0 ≤ c q y := sum_nonneg fun _ _ => hq _
  have he : (∑ y, c q y) = ∑ x ∈ s, m q x := sum_comm
  have hcol : (∑ y, |c p y - c q y|) ≤ ∑ x ∈ s, ∑ y, |p (x,y) - q (x,y)| := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    dsimp only [c]
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hrow : (∑ x ∈ s, |m p x - m q x|) ≤ ∑ x ∈ s, ∑ y, |p (x,y) - q (x,y)| := by
    refine sum_le_sum fun x _ => ?_
    dsimp only [m]
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  change (∑ x ∈ s, ∑ y, |u x * c p y - v x * c q y|) ≤ _
  calc
    _ ≤ ∑ x ∈ s, ∑ y, (u x * |c p y - c q y| + |u x-v x| * c q y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have h := abs_sub_le (u x * c p y) (u x * c q y) (v x * c q y)
      rwa [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (hu x),abs_of_nonneg (hc y)] at h
    _ = (∑ x ∈ s, u x) * (∑ y, |c p y-c q y|) +
        (∑ y, c q y) * (∑ x ∈ s, |u x-v x|) := by
      rw [mul_comm (∑ y, c q y)]
      simp only [sum_add_distrib,← mul_sum,← sum_mul]
    _ ≤ _ := by
      rw [he,show (3 : ℝ) = 1+2 by norm_num,add_mul,one_mul]
      exact add_le_add ((mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _)
        (sum_normalized_le_one s (m p))).trans hcol)
        ((normalized_error s hm hn).trans (mul_le_mul_of_nonneg_left hrow zero_le_two))

omit [Fintype V] in
private theorem sum_fibers (a : U → K) (f : U → ℝ) :
    (∑ k ∈ univ.image a, ∑ x ∈ fiber a k, f x) = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem a hx) f

/-- The redraw with each law's own left marginal changes by at most three times the input error. -/
theorem redrawLeft_stable (a : U → K) {p q : U × V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    (∑ x, |redrawLeft a (fun u => ∑ v, p (u,v)) p x -
      redrawLeft a (fun u => ∑ v, q (u,v)) q x|) ≤ 3 * ∑ x, |p x - q x| := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_fibers a,← sum_fibers a,mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (fiber_redraw_error (fiber a k) hp hq)
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  simp only [redrawLeft,mem_fiber.mp hx,mass]

/-- The one-sided ring error is Lipschitz for the total absolute difference of finite laws. -/
theorem ringLeft_stable (a : U → K) {p q : U × V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    |Label.ringLeft a p - Label.ringLeft a q| ≤ 4 * ∑ x, |p x - q x| := by
  let P := redrawLeft a (fun u => ∑ v, p (u,v)) p
  let Q := redrawLeft a (fun u => ∑ v, q (u,v)) q
  change |(∑ x, |p x - P x|) - (∑ x, |q x - Q x|)| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (|p x - q x| + |P x - Q x|) := by
      refine sum_le_sum fun x _ => (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [show (p x-P x)-(q x-Q x) = (p x-q x)-(P x-Q x) by ring]
      exact (abs_sub_le (p x-q x) 0 (P x-Q x)).trans_eq (by rw [sub_zero,zero_sub,abs_neg])
    _ ≤ _ := by
      rw [sum_add_distrib,show (4 : ℝ) = 1+3 by norm_num,add_mul,one_mul]
      exact add_le_add le_rfl (redrawLeft_stable a hp hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
