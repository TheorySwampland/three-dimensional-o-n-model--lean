module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Enlarge.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Price all three terms on the measured time segment. Only the elapsed time occurs in the discount. The fixed inner ratio is selected after the posterior tail threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge

open Meet.Green (discount)
open Real (exp)
variable {M t i R a b P n : ℕ} {B D H c d : ℝ}

theorem room (hp : 2*P ≤ M) : P*(1+M/(2*P+1)) ≤ M := by
  have h := Nat.mul_div_le M (2*P+1)
  rw [add_mul,one_mul,mul_assoc] at h
  have h₁ : 2*(P*(M/(2*P+1))) ≤ M := (Nat.le_add_right _ _).trans h
  rw [mul_add,mul_one]
  omega

theorem time (R i : ℕ) :
    discount 1 (((R+i:ℕ):ℤ)-R) = exp i := by
  rw [discount,Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast,one_mul]

theorem estimate (hB : 0 < B) (hD : 1 ≤ D) (hH : 0 < H)
    (hi : i ≤ t) (R : ℕ) (a b M : ℕ) (c d : ℝ) :
    let X := B*discount 1 (((R+i:ℕ):ℤ)-R)*(1+M)^a *
      (D*(1+M)^b*H*exp (t-d*M))
    let Y := B*discount 1 (((R+i:ℕ):ℤ)-R)*exp (-(c*M)) *
      (D*(1+M)^b*H*exp t)
    X+X+Y ≤ max 1 (3*B*D)*(1+M)^(a+b)*H*exp (2*t-min c d*M) := by
  let K := B*D*(1+M)^(a+b)*H
  have hD₀ := zero_le_one.trans hD
  have hK : 0 ≤ K := by unfold K; positivity
  have h₁ : (i:ℝ)+(t-d*M) ≤ 2*t-min c d*M := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hi,
      mul_le_mul_of_nonneg_right (min_le_right c d) (Nat.cast_nonneg M : 0 ≤ (M:ℝ))]
  have h₂ : (i:ℝ)+(-(c*M))+t ≤ 2*t-min c d*M := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hi,
      mul_le_mul_of_nonneg_right (min_le_left c d) (Nat.cast_nonneg M : 0 ≤ (M:ℝ))]
  dsimp only
  rw [time]
  have hx : B*exp i*(1+M)^a*(D*(1+M)^b*H*exp (t-d*M)) ≤
      K*exp (2*t-min c d*M) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hK)
    rw [Real.exp_add (i:ℝ)]
    unfold K
    rw [pow_add]
    ring
  have hy : B*exp i*exp (-(c*M))*(D*(1+M)^b*H*exp t) ≤
      K*exp (2*t-min c d*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hK)
    rw [Real.exp_add,Real.exp_add]
    have hm : (1+(M:ℝ))^b ≤ (1+(M:ℝ))^(a+b) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.le_add_left _ _)
    have hz := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ B*exp i*exp (-(c*M))*D*H*exp t by positivity)
    unfold K
    convert hz using 1 <;> ring
  refine (add_le_add (add_le_add hx hx) hy).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 1 (3*B*D)) (by positivity)) hH.le) (Real.exp_pos _).le)
  unfold K
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge
end
