module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total squared radius moves affinely towards the boundary.
The inside and the outside of the joint ball are both preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open Real

variable {C δ : ℝ}

theorem rotate_centers {E : Type} (θ : ℝ) (q : Stream.Center E → ℂ) (e : E) (p : Bool) :
    rotate θ (fun l => q (e,l)) p = Rotation.centers θ q (e,p) := rfl

theorem rotate_zero (q : Bool → ℂ) : rotate 0 q = q := by
  funext p
  cases p <;> simp [rotate]

theorem rotate_add (θ φ : ℝ) (q : Bool → ℂ) :
    rotate (θ+φ) q = rotate θ (rotate φ q) := by
  funext p
  exact congrFun (Rotation.centers_add θ φ (fun l : Stream.Center Unit => q l.2)) ((),p)

theorem rotate_lift (C δ θ : ℝ) (neg : Bool) (q : Bool → ℂ) :
    rotate θ (lift C δ θ neg q) = bump C δ neg (rotate θ q) := by
  rw [lift, ← rotate_add, add_neg_cancel, rotate_zero]

theorem energy_rotate (θ : ℝ) (q : Bool → ℂ) : energy (rotate θ q) = energy q :=
  Rotation.norm_pair θ _ _

theorem coord_sq_le (q : Bool → ℂ) (p : Bool) : ‖q p‖^2 ≤ energy q := by
  cases p
  · exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sq_true (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (neg : Bool) (q : Bool → ℂ) :
    ‖bump C δ neg q true‖^2 = (1-δ)*‖q true‖^2+δ*C^2 := by
  have h : 0 < 1 - δ := by linarith
  rw [bump_true, Push.norm_signed, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sq_sqrt (by positivity)]

theorem sq_false (C : ℝ) (hd' : δ ≤ 1/2) (neg : Bool) (q : Bool → ℂ) :
    ‖bump C δ neg q false‖^2 = (1-δ)*‖q false‖^2 := by
  rw [bump_false, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq_sqrt (by linarith : 0 ≤ 1-δ)]

theorem energy_bump (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (neg : Bool) (q : Bool → ℂ) :
    energy (bump C δ neg q) = (1-δ)*energy q + δ*C^2 := by
  rw [energy, sq_true C hd hd', sq_false C hd', energy]
  ring

theorem energy_lift (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (θ : ℝ) (neg : Bool) (q : Bool → ℂ) :
    energy (lift C δ θ neg q) = (1-δ)*energy q + δ*C^2 := by
  rw [lift, energy_rotate, energy_bump C hd hd', energy_rotate]

theorem ball_bump (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (neg : Bool) (q : Bool → ℂ) :
    energy (bump C δ neg q) ≤ C^2 ↔ energy q ≤ C^2 := by
  rw [energy_bump C hd hd']
  conv_rhs => rw [← mul_le_mul_iff_right₀ (by linarith : 0 < 1-δ)]
  constructor <;> intro h <;> linarith only [h]

theorem ball_lift (C : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (θ : ℝ) (neg : Bool) (q : Bool → ℂ) :
    energy (lift C δ θ neg q) ≤ C^2 ↔ energy q ≤ C^2 := by
  rw [lift, energy_rotate, ball_bump C hd hd', energy_rotate]

theorem energy_le (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : δ*C^2 ≤ 1)
    (neg : Bool) (q : Bool → ℂ) : energy (bump C δ neg q) ≤ energy q + 1 := by
  rw [energy_bump C hd hd']
  exact add_le_add (mul_le_of_le_one_left (energy_nonneg _) (sub_le_self _ hd.le)) hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
