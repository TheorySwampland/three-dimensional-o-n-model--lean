module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The short first radius and the joint ball bound the change in
both coordinates before and after undoing the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open Real

variable {C δ : ℝ}

theorem rotate_sub (θ : ℝ) (q r : Bool → ℂ) :
    rotate θ (q - r) = rotate θ q - rotate θ r := by
  funext p
  cases p <;> simp only [rotate, Pi.sub_apply, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem close_true (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) (ht : ‖q true‖ ≤ 1) :
    ‖bump C δ neg q true - q true‖ ≤ 5/2 := by
  have hr : ‖bump C δ neg q true‖^2 ≤ 2 := by
    rw [sq_true C hd hd']
    linarith only [hs, mul_nonneg hd.le (sq_nonneg ‖q true‖),
      pow_le_pow_left₀ (norm_nonneg _) ht 2]
  exact (norm_sub_le _ _).trans (by nlinarith only [hr,ht])

theorem close_false (hC : 1 ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) (hq : energy q ≤ C^2) :
    ‖bump C δ neg q false - q false‖ ≤ 1 := by
  have hc := zero_le_one.trans hC
  have hu := sq_sqrt (by linarith : 0 ≤ 1-δ)
  have hu' : √(1-δ) ≤ 1 := by nlinarith only [hd, hu]
  have hx : 1-δ ≤ √(1-δ) := le_sqrt_of_sq_le (by nlinarith)
  have hr : |√(1-δ)-1| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := (sq_le_sq₀ (norm_nonneg _) hc).mp ((coord_sq_le q false).trans hq)
  rw [bump_false, ← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hr ht (norm_nonneg _) hd.le).trans
    ((mul_le_mul_of_nonneg_left (by nlinarith : C ≤ C^2) hd.le).trans hs)

theorem close_energy (hC : 1 ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) (hq : energy q ≤ C^2) (ht : ‖q true‖ ≤ 1) :
    energy (bump C δ neg q - q) ≤ 9 := by
  rw [energy, Pi.sub_apply, Pi.sub_apply]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (close_true hd hd' hs neg q ht) 2,
    pow_le_pow_left₀ (norm_nonneg _) (close_false hC hd hd' hs neg q hq) 2]

theorem close_bump (hC : 1 ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) (hq : energy q ≤ C^2) (ht : ‖q true‖ ≤ 1) (p : Bool) :
    ‖bump C δ neg q p - q p‖ ≤ 3 := by
  have h := (coord_sq_le _ p).trans (close_energy hC hd hd' hs neg q hq ht)
  rw [Pi.sub_apply] at h
  nlinarith only [h]

theorem close_lift (hC : 1 ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (θ : ℝ) (neg : Bool) (q : Bool → ℂ) (hq : energy q ≤ C^2)
    (ht : ‖rotate θ q true‖ ≤ 1) (p : Bool) : ‖lift C δ θ neg q p - q p‖ ≤ 3 := by
  have he : energy (lift C δ θ neg q - q) ≤ 9 := by
    rw [← energy_rotate θ, rotate_sub, rotate_lift]
    exact close_energy hC hd hd' hs neg _ ((energy_rotate θ q).le.trans hq) ht
  have h := (coord_sq_le _ p).trans he
  rw [Pi.sub_apply] at h
  nlinarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
