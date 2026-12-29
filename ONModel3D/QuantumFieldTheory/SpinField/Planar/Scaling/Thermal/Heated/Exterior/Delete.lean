module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Cost

/-! For a neutral word of degree 2k, deleting one vertex costs
a product of two arms times a polynomial of degree k-1 in the
opposite-charge pair bound. All bounds use the same factor per pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (g : Graph I E) (o : I) {p n : I → ℕ} {k : ℕ} {D A r : ℝ} {Q : I → ℝ}

def loss (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => ((k:ℝ)+1) * (loss D k * D + cost D k)

theorem loss_nonneg (hD : 0 ≤ D) (k : ℕ) : 0 ≤ loss D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [loss]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih hD) (cost_nonneg hD _))

private theorem scale {x y z : ℝ} (hr : 0 < r) (k : ℕ) :
    r^(k+1) * ((A * loss D k / r^k) * x + y * z) =
      A * loss D k * (r*x) + r^k * y * (r*z) := by
  rw [pow_succ]
  field_simp

theorem delete (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hp : ∑ i, p i = k) (hn : ∑ i, n i = k)
    (h : ∀ i, p i ≠ 0 → ∀ j, n j ≠ 0 → r * response g 1 i j ≤ D)
    (ha : ∀ i, p i ≠ 0 → ∀ j, n j ≠ 0 →
      r * (response g 1 i o * response g 1 o j) ≤ A)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ 1) :
    r^k * residual g (hold o 1 Q) p n ≤ r^k * residual g (hold o 0 Q) p n + A * loss D k := by
  induction k generalizing p n Q with
  | zero => rw [empty hp,empty hn,residual_zero,residual_zero,loss,mul_zero,add_zero]
  | succ k ih =>
    obtain ⟨a,ha'⟩ := pick hp
    let p' : I → ℕ := p - Pi.single a 1
    let B := A * loss D k / r^k
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hA (loss_nonneg hD k)) (pow_nonneg hr.le _)
    have he : p = p' + Pi.single a 1 := (restore_single ha').symm
    have hp' : ∑ i, p' i = k := less hp ha'
    have ht (b : I) (hb : n b ≠ 0) (q : I → ℝ) (hq : 0 ≤ q) (hq' : q ≤ Q) :
        residual g (hold o 1 q) p' (n - Pi.single b 1) ≤
          residual g (hold o 0 q) p' (n - Pi.single b 1) + B := by
      have hh := ih hp' (less hn hb) (fun i hi j hj => h i (keep hi) j (keep hj))
        (fun i hi j hj => ha i (keep hi) j (keep hj)) hq (hq'.trans hQ')
      rw [← sub_le_iff_le_add',show B = A * loss D k / r^k from rfl,
        le_div_iff₀ (pow_pos hr k),mul_comm, mul_sub]
      exact sub_le_iff_le_add'.mpr hh
    have hu := split g o p' n hQ hQ' (fun _ => B) (fun _ => hB) ht a
    rw [he]
    refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hr.le _)).trans ?_
    rw [mul_add,add_le_add_iff_left,Finset.mul_sum]
    have hw (b : I) (hb : n b ≠ 0) :
        r^(k+1) * (B * response g 1 a b +
          residual g 1 p' (n - Pi.single b 1) * (response g 1 a o * response g 1 o b)) ≤
        A * loss D k * D + cost D k * A := by
      have hb' := bound g hr hD hp' (less hn hb)
        (fun i hi j hj => h i (keep hi) j (keep hj))
      rw [show B = A * loss D k / r^k from rfl,scale hr]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h a ha' b hb) (mul_nonneg hA (loss_nonneg hD k)))
        (mul_le_mul hb' (ha a ha' b hb)
          (mul_nonneg hr.le (mul_nonneg (response_nonneg _ _ _ _) (response_nonneg _ _ _ _)))
          (cost_nonneg hD _))
    refine le_trans ?_ ((weighted hn hw).trans_eq ?_)
    · exact le_of_eq (Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _)
    rw [Nat.cast_succ,loss]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
