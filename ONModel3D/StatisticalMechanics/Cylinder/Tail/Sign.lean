module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Reading
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Mean
import ONModel3D.StatisticalMechanics.Cylinder.Sign.Conditional
import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Sign

/-! The sign relative to the sampled spin and the sign relative to
the positive axis differ by a fixed relabelling. Their conditional
covariances have the same absolute value, including at zero amplitude. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory
open Stiffness.Mark (along vectors signMean signSum mass)
open Direction (north)
open Conditional (bit bit_abs bit_mul)
open FixedCenter.Large.Sign (flip energy switch load)
open Displacement (covariance sign_shift sign_linear)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}

omit [Fintype T] in
theorem interaction_eq (β : ℝ) (p : Site →+ T) :
    Sign.interaction β p = High.J β p := by
  funext x y
  exact Finset.sum_congr rfl fun i _ => by simp only [eq_comm]

theorem sign_eq (β h : ℝ) (p : Site →+ T) (σ : T → Spin N) (F : (T → ℤˣ) → ℝ) :
    Conditional.mean (Sign.action β p h) σ F =
      signMean (High.J β p) (fun _ => h) F (Sign.axis σ) := by
  have he (ε) : Sign.action β p h (flip 0 ε σ) =
      energy (High.J β p) (switch ε (Sign.axis σ)) +
      load (fun _ => h) (switch ε (Sign.axis σ)) + Sign.remainder β p σ := by
    rw [Sign.action_split, Sign.axis_flip, ← interaction_eq]
    exact congrArg (_ + ·) (Sign.blind_remainder ε σ)
  rw [Conditional.mean,signMean,mass,signSum,signSum,
    div_div_div_cancel_right₀ (by positivity)]
  simp only [he, Real.exp_add, one_mul, ← mul_assoc, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rfl

omit [AddCommGroup T] in
theorem covariance_abs (J : T → T → ℝ) (g a : T → ℝ) (i j : T) :
    covariance J g a i j = covariance J g (fun x => |a x|) i j := by
  obtain ⟨z,hz⟩ := Displacement.sign_abs a
  let B (s : T → ℤˣ) := bit i s * bit j s
  have hi (x : T) (s : T → ℤˣ) : bit x (s*z) = bit x z * bit x s :=
    (bit_mul x _ _).trans (mul_comm ..)
  have hb (s : T → ℤˣ) : B (s*z) = B z * B s := by
    unfold B; rw [hi,hi,mul_mul_mul_comm]
  change |signMean J g B a - signMean J g (bit i) a * signMean J g (bit j) a| =
    |signMean J g B _ - signMean J g (bit i) _ * signMean J g (bit j) _|
  rw [← hz, ← sign_shift J g a B z, ← sign_shift J g a (bit i) z,
    ← sign_shift J g a (bit j) z]
  simp only [hb,hi,sign_linear]
  rw [mul_mul_mul_comm (bit i z),← show B z = bit i z * bit j z from rfl,
    ← mul_sub,abs_mul,show |B z| = 1 by unfold B; rw [abs_mul,bit_abs,bit_abs,one_mul],one_mul]

theorem corr_eq (β h : ℝ) (p : Site →+ T) (σ : T → Spin N) (x y : T) :
    |Conditional.corr (Sign.action β p h) σ x y| =
      covariance (High.J β p) (along (north N).val (fun _ => h • (north N).val))
        (fun i => |along (north N).val (vectors σ) i|) x y := by
  have he : along (north N).val (fun _ : T => h • (north N).val) = fun _ => h := by
    funext i
    simp [along,north,EuclideanSpace.inner_single_left]
  have ha : along (north N).val (vectors σ) = Sign.axis σ := by
    funext i
    simp [along,north,vectors,Sign.axis,EuclideanSpace.inner_single_left]
  rw [he,ha,← covariance_abs]
  simp only [Conditional.corr,sign_eq]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
