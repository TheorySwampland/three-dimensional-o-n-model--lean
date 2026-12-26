module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Separate

/-! Grouping a sheet in the expansion of xy-cft/stress/ring.md.
First read successive chains out of the negative labels of the new group.
Until one of these meets an outside label, the possible unmatched positive
label stays undetermined. At termination there is at most one such label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
  {q : I → ℝ} {p n a b : I → ℕ}

private theorem terminal (q : I → ℝ) (p n : I → ℕ) (ha : total a ≤ 1) :
    residual g q (p + a) (n + 0) ≤ residual g q p n * residual g q a 0 +
      single g q p n a 0 + cross g q p n a 0 := by
  refine le_add_of_le_of_nonneg ?_ (cross_nonneg ..)
  rw [add_zero]
  rcases Nat.eq_zero_or_pos (total a) with h | h
  · rw [total_eq_zero.mp h, add_zero, residual_zero, mul_one]
    exact le_add_of_nonneg_right (single_nonneg ..)
  obtain ⟨i, rfl⟩ := unit_of_total_one (show total a = 1 by omega)
  refine le_add_of_nonneg_of_le (mul_nonneg (residual_nonneg ..) (residual_nonneg ..)) ?_
  rw [single, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hji => by simp [Pi.single_eq_of_ne hji])]
  have he : (Pi.single i 1 : I → ℕ) - Pi.single i 1 = 0 := funext fun _ => Nat.sub_self _
  simp only [he, Pi.single_eq_same, Nat.cast_one, one_mul, residual_zero, mul_one, le_refl]

theorem group_le (hq : 0 ≤ q) (h : total a ≤ total b + 1) :
    residual g q (p + a) (n + b) ≤ residual g q p n * residual g q a b +
      single g q p n a b + cross g q p n a b := by
  induction hb : total b generalizing q a b with
  | zero =>
    rw [hb] at h
    rw [total_eq_zero.mp hb]
    exact terminal g q p n h
  | succ m ih =>
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (show b ≠ 0 by intro he; simp [he] at hb)
    let c := b - Pi.single x 1
    have he : c + Pi.single x 1 = b := Sector.restore_single hx
    have hm : total c = m := Nat.succ.inj
      (show Nat.succ (total c) = Nat.succ m from (total_sub_single (Nat.pos_of_ne_zero hx)).trans hb)
    let F := fun a' r => residual g r p n * residual g r a' c
    let U := fun a' r => single g r p n a' c
    let V := fun a' r => cross g r p n a' c
    have hF (a') : Continuous (F a') := (continuous_residual ..).mul (continuous_residual ..)
    have hU (a') : Continuous (U a') := continuous_single ..
    have hV (a') : Continuous (V a') := continuous_cross ..
    have hi : follow g q x a (fun a' r => residual g r (p+a') (n+c)) ≤
        follow g q x a (fun a' r => F a' r + U a' r + V a' r) := by
      refine follow_mono g hq x a (fun _ => continuous_residual ..)
        (fun a' => ((hF a').add (hU a')).add (hV a')) ?_
      intro i hi r hr _
      exact ih hr (by have := total_sub_single hi; omega) hm
    rw [follow_add g (F := fun a' r => F a' r + U a' r) hq x a (fun a' => (hF a').add (hU a')) hV, follow_add g hq x a hF hU] at hi
    rw [← he, ← follow_pair g hq x p n a c]
    refine (add_le_add_left hi _).trans ?_
    rw [add_assoc (_ + _)]
    exact add_le_add (add_le_add (follow_product g hq x p n a c)
      (follow_single g hq x p n a c)) (follow_cross g hq x p n a c)

/-- The isolated positive label can only occur in a group of net charge one. -/
theorem single_zero (g : Graph I E) (q : I → ℝ) (p n : I → ℕ)
    (h : total a ≠ total b + 1) : single g q p n a b = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  rw [residual_unbalanced g (p := a - Pi.single i 1) (n := b) (by
    have := total_sub_single (Nat.pos_of_ne_zero hi)
    omega) q, mul_zero]

theorem balanced (hq : 0 ≤ q) (h : total a = total b) :
    residual g q (p + a) (n + b) ≤ residual g q p n * residual g q a b +
      cross g q p n a b := by
  have hc := group_le g (p := p) (n := n) hq (show total a ≤ total b + 1 by omega)
  rwa [single_zero g q p n (by omega), add_zero] at hc

theorem odd (hq : 0 ≤ q) (h : total a = total b + 1) :
    residual g q (p + a) (n + b) ≤ single g q p n a b + cross g q p n a b := by
  have hc := group_le g (p := p) (n := n) hq h.le
  rwa [residual_unbalanced g (p := a) (n := b) (by omega) q, mul_zero, zero_add] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
