module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Low

/-! Choose the inverse block scale proportional to the ratio of the square roots
of the total intensity and of the weight. When this exceeds one, boundedness
already suffices. See center/adaptive.md following (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

def factor (C : ℝ) : ℝ := 4 * highConstant C + 1

def allowance (C : ℝ) : ℝ := 36 * factor C + 128 * Real.exp (242 * C) + 4

def loss (C v : ℝ) : ℝ := allowance C * (1 + Real.log v ^ 2)

variable {C v z d K y : ℝ}

theorem factor_ge (hC : 0 < C) : 1 ≤ factor C := by
  unfold factor
  linarith [highConstant_pos hC]

theorem loss_ge (hC : 0 < C) (v : ℝ) : 1 ≤ loss C v := by
  have h : 1 ≤ allowance C := by
    unfold allowance
    linarith [factor_ge hC, Real.exp_pos (242 * C)]
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_right (sq_nonneg _))

private theorem factor_small (hC : 0 < C) (hK : 0 ≤ K) (v : ℝ) :
    36 * factor C ≤ K / 2 + loss C v := by
  have hA : 0 ≤ allowance C := by
    unfold allowance
    linarith [factor_ge hC, Real.exp_pos (242 * C)]
  have h := mul_nonneg hA (sq_nonneg (Real.log v))
  unfold loss allowance at *
  linarith [Real.exp_pos (242 * C)]

private theorem factor_large (hC : 0 < C) (v : ℝ) :
    16 * factor C * Real.log v ^ 2 + 128 * Real.exp (242 * C) + 4 ≤ loss C v := by
  have hf : 0 ≤ factor C := zero_le_one.trans (factor_ge hC)
  have ht := mul_nonneg hf (sq_nonneg (Real.log v))
  have he := mul_nonneg (Real.exp_pos (242 * C)).le (sq_nonneg (Real.log v))
  unfold loss allowance
  linarith [sq_nonneg (Real.log v)]

private theorem high_absorb (hC : 0 < C) (hK : 0 ≤ K) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    2 * (highConstant C * u ^ 2 * K / (factor C * u / t)) ≤ K / 2 * u * t := by
  have hf : 0 < factor C := one_pos.trans_le (factor_ge hC)
  have hh : 2 * highConstant C ≤ factor C / 2 := by unfold factor; linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ u ^ 2 * K)) (le_of_eq ?_))
  · ring
  · field_simp

private theorem scale_large (hC : 0 < C) (hK : 0 ≤ K) (hv : 0 < v)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (hv' : v ≤ u ^ 2)
    (ht' : t ≤ 1) (hlt : factor C * u < t)
    (h : ∀ X : ℝ, 0 < X → X ≤ 1 → u ^ 2 ≤ X ^ 2 →
      y ≤ 2 * (highConstant C * u ^ 2 * K / X) +
        16 * X * Real.log v ^ 2 * t ^ 2 + (128 * Real.exp (242 * C) * X * v + 4 * v)) :
    y ≤ (K / 2 + loss C v) * u * t := by
  let X := factor C * u / t
  have hf : 1 ≤ factor C := factor_ge hC
  have hf₀ : 0 < factor C := one_pos.trans_le hf
  have hx : 0 < X := by unfold X; positivity
  have hx' : X ≤ 1 := (div_le_one ht).mpr hlt.le
  have hut : u ≤ factor C * u := le_mul_of_one_le_left hu.le hf
  have hux : u ≤ X := (le_div_iff₀ ht).mpr ((mul_le_of_le_one_right hu.le ht').trans hut)
  have hvu : v ≤ u * t :=
    hv'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (hut.trans hlt.le) hu.le)
  have h₁ := h X hx hx' (pow_le_pow_left₀ hu.le hux 2)
  have h₂ : 16 * X * Real.log v ^ 2 * t ^ 2 = 16 * factor C * Real.log v ^ 2 * u * t := by
    unfold X
    field_simp
  have h₃ := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hv.le hx').trans hvu)
    (by positivity : 0 ≤ 128 * Real.exp (242 * C))
  have h₄ := mul_le_mul_of_nonneg_right (factor_large hC v) (mul_pos hu ht).le
  have h₅ : 2 * (highConstant C * u ^ 2 * K / X) ≤ K / 2 * u * t := high_absorb hC hK hu ht
  linarith

theorem improve (hC : 0 < C) (hK : 0 ≤ K) (hv : 0 < v) (hvz : v ≤ z)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hc : y ≤ 36 * d)
    (h : ∀ X : ℝ, 0 < X → X ≤ 1 → z ≤ X ^ 2 →
      y ≤ 2 * (highConstant C * z * K / X) +
        16 * X * Real.log v ^ 2 * d + (128 * Real.exp (242 * C) * X * v + 4 * v)) :
    y ≤ (K / 2 + loss C v) * Real.sqrt z * Real.sqrt d := by
  have hz := hv.trans_le hvz
  have hu := Real.sqrt_pos.mpr hz
  have ht := Real.sqrt_nonneg d
  have ht' : Real.sqrt d ≤ 1 := (Real.sqrt_le_sqrt hd1).trans_eq Real.sqrt_one
  rcases le_or_gt (Real.sqrt d) (factor C * Real.sqrt z) with hle | hlt
  · have h₁ := mul_le_mul_of_nonneg_right hle ht
    have h₂ := mul_le_mul_of_nonneg_right (factor_small hC hK v) (mul_nonneg hu.le ht)
    rw [Real.mul_self_sqrt hd] at h₁
    linarith
  · have ht₀ : 0 < Real.sqrt d :=
      (mul_pos (one_pos.trans_le (factor_ge hC)) hu).trans hlt
    refine scale_large hC hK hv hu ht₀ ((Real.sq_sqrt hz.le).symm ▸ hvz) ht' hlt ?_
    rw [Real.sq_sqrt hz.le, Real.sq_sqrt hd]
    exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
