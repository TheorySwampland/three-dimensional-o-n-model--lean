module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Bench
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a uniformly small perturbation measured by both height and Lipschitz
constant. The relative bound on its source tangent preserves positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}
open Source.Insertion (driveTest)

variable {D E m L B₀ : ℝ} {W : Point 2 → ℝ}

def shrink (D : ℝ) (g : Point 2 → ℝ) := (D^10)⁻¹ • g

structure Tame (D : ℝ) (f : Point 2 → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ D
  slope : ∀ x y, |f x - f y| ≤ D*dist x y

theorem Tame.nonneg (h : Tame D f) : 0 ≤ D := (abs_nonneg _).trans (h.bound 0)

theorem Tame.mul (h : Tame D f) (k : Tame E g) : Tame (2*D*E) (f*g) := by
  have hd := h.nonneg
  have he := k.nonneg
  constructor
  · intro x
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (h.bound x) (k.bound x) (abs_nonneg _) hd).trans
      (by linarith only [mul_nonneg hd he])
  intro x y
  rw [Pi.mul_apply,Pi.mul_apply,show f x*g x - f y*g y =
    f x * (g x-g y) + (f x-f y)*g y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (h.bound x) (k.slope x y) (abs_nonneg _) hd)
    (mul_le_mul (h.slope x y) (k.bound y) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem Tame.shrink (h : Tame D g) (hd : 0 < D) : Tame (D⁻¹^9) (shrink D g) := by
  have he : (D^10)⁻¹*D = D⁻¹^9 := by field_simp
  constructor
  · intro x
    rw [Variation.shrink,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (D^10)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (h.bound x) (by positivity)).trans_eq he
  intro x y
  simp only [Variation.shrink,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (D^10)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (h.slope x y)
    (by positivity : 0 ≤ (D^10)⁻¹)).trans_eq (by rw [← mul_assoc,he])

theorem Uniform.value (h : Uniform ν (n+1) A) (x : ℝ) :
    |codim ν x| ≤ A := by simpa only [iteratedDeriv_zero] using h.2 0 (Nat.zero_le _) x

theorem Uniform.slope (h : Uniform ν (n+1) A) (hν : IsFreeBoundaryState betaChi ν)
    (x y : ℝ) : |codim ν x - codim ν y| ≤ A*|x-y| := by
  have hd := (optical_smooth hν).differentiable (by simp)
  have hb (t : ℝ) (_ : t ∈ uIcc y x) : ‖deriv (codim ν) t‖ ≤ A := by
    simpa only [Real.norm_eq_abs,iteratedDeriv_one] using h.2 1 (by omega) t
  have he := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivAt.hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using he

theorem Data.tame (h : Data F B D E m W ω g) (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : Uniform F.ν (n+1) A) (hA : A ≤ D) :
    Tame (D^2) (fun x => -codim F.ν (F.t+ω x)) := by
  have hd := ha.1.trans hA
  constructor
  · intro x
    rw [abs_neg]
    exact ((ha.value _).trans hA).trans (by nlinarith)
  intro x y
  rw [neg_sub_neg,abs_sub_comm]
  have he := ha.slope hν (F.t+ω x) (F.t+ω y)
  rw [add_sub_add_left_eq_sub] at he
  exact he.trans ((mul_le_mul hA (h.regular.shift x y) (abs_nonneg _) (zero_le_one.trans hd)).trans_eq
    (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
