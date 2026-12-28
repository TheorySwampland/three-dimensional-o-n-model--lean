module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Density
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The open box near a wall uses a fixed fraction of the clearance.
Rounding costs a factor of two even at the first level, where the
exponent of the clearance is negative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open NonGaussian Threshold

def nearRadius (r : ℕ) (N α h K x : ℝ) :=
  ⌊(r:ℝ) * N^(x-sigma α h) / K⌋₊

def whiteCost (ν : State) (R r : ℕ) (N α h K x : ℝ) :=
  whitePrice ν α R r * (((r:ℝ)*N^(x+h))^3 * axial ν (nearRadius r N α h K x))

variable {ν : State} {α C N h K x : ℝ} {r R : ℕ}

namespace Resolution

variable (t : Resolution ν α C N h r)
include t

theorem inner_room {p : ℕ} (hp : 1 ≤ p) (he : (R:ℝ)/r = N)
    (hr : N^(4*p) ≤ R) (hk : K ≤ N) : K * N^(sigma α h) ≤ r := by
  have h₁ : sigma α h ≤ 1 := by
    linarith only [t.narrow,t.fine,epsilon_le t.growth.pos t.growth.small,t.growth.small]
  have h₂ := mul_le_mul hk (Real.rpow_le_self_of_one_le t.large.le h₁)
    (Real.rpow_nonneg t.pos.le _) t.pos.le
  refine h₂.trans (le_of_mul_le_mul_right ?_ t.pos)
  rw [← outer_eq t.inner he,← sq,← pow_succ]
  exact (pow_le_pow_right₀ t.large.le (by omega : 2+1 ≤ 4*p)).trans hr

theorem near (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) (hx : 0 ≤ x) :
    let i := nearRadius r N α h K x
    1 ≤ i ∧ i ≤ radius r N x ∧ (radius r N x : ℝ) / i ≤ 2*K * N^(sigma α h) := by
  let i := nearRadius r N α h K x
  have hp := zero_lt_one.trans_le hk
  have hs := Real.rpow_pos_of_pos t.pos (sigma α h)
  have h₁ : 1 ≤ (r:ℝ) * N^(x-sigma α h) / K := by
    rw [Real.rpow_sub t.pos,← mul_div_assoc,one_le_div hp,le_div_iff₀ hs]
    exact hr.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow t.large.le hx))
  have hi : 1 ≤ i := (Nat.one_le_floor_iff _).mpr h₁
  refine ⟨hi,Nat.floor_mono ?_,?_⟩
  · refine (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _)) hk).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.large.le
      (sub_le_self _ t.reserve.le)) (Nat.cast_nonneg _)
  · have h₂ : (r:ℝ) * N^(x-sigma α h) / K / 2 < i := Nat.div_two_lt_floor h₁
    rw [Real.rpow_sub t.pos,← mul_div_assoc,div_lt_iff₀ (by norm_num),
      div_lt_iff₀ hp,div_lt_iff₀ hs] at h₂
    rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]
    exact (radius_bound t.inner t.large.le hx).2.trans (h₂.le.trans_eq (by ring))

theorem near_magnetic (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) (hx : 0 ≤ x) :
    axial ν (nearRadius r N α h K x) ≤
      C^2 * (2*K)^2 * N^(2*sigma α h) * axial ν (radius r N x) := by
  obtain ⟨hi,hi',hi''⟩ := t.near hk hr hx
  have ha := t.growth.magnetic_upper hi hi'
  have hb := (one_le_div (Nat.cast_pos.mpr hi : 0 < (nearRadius r N α h K x : ℝ))).mpr
    (Nat.cast_le.mpr hi')
  have hc := Real.rpow_le_rpow_of_exponent_le hb
    (show 3/2-2*α ≤ 2 by linarith only [t.growth.pos])
  rw [Real.rpow_two] at hc
  rw [← div_le_iff₀ (axial_pos t.growth.free _)]
  refine ha.trans ((mul_le_mul_of_nonneg_left (hc.trans
    (pow_le_pow_left₀ (zero_le_one.trans hb) hi'' 2)) (sq_nonneg C)).trans_eq ?_)
  rw [mul_pow,← Real.rpow_mul_natCast t.pos.le,Nat.cast_two,mul_comm (sigma α h),mul_assoc]

end Resolution

theorem Level.gaussian (t : Level ν α C N h r x) (he : (R:ℝ)/r = N)
    (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) :
    whiteCost ν R r N α h K x ≤ C^3 * (2*K)^2 *
      N^(d α (D ν r N) - 3 + 2*epsilon α + 3*x - Q ν r N x + 3*h + 2*sigma α h) := by
  have hn := t.pos
  have hw := density_pos t.growth.free α t.inner (outer_pos t.inner he t.large.le)
  let M := C^2 * (2*K)^2 * N^(2*sigma α h)
  have hm : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ whitePrice ν α R r * (((r:ℝ)*N^(x+h))^3 * (M * axial ν (radius r N x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (t.near_magnetic hk hr t.start) (by positivity)) hw.le
    _ = M * (whitePrice ν α R r * (((r:ℝ)*N^(x+h))^3 * axial ν (radius r N x))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (t.growth.density_bound t.inner he t.large (x+h) x) hm).trans_eq (by
        unfold M
        rw [mul_mul_mul_comm,← Real.rpow_add hn]
        ring_nf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
