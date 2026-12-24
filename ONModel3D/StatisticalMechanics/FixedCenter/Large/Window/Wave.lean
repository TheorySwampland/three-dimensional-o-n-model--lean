module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite sums of cosines on a coordinate space. Gaussian smoothing only
changes their coefficients. They replace the noisy records of
uniform-phase-diagram/center/smooth.md, lines 30–51. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

structure Wave (κ : Type*) where
  Index : Type
  finite : Fintype Index
  coeff : Index → ℝ
  freq : Index → κ → ℝ
  phase : Index → ℝ

attribute [instance] Wave.finite

namespace Wave

variable {κ : Type*} [Fintype κ] (w v : Wave κ)

def angle (m : w.Index) (u : κ → ℝ) : ℝ := ∑ k, w.freq m k * u k + w.phase m

def value (u : κ → ℝ) : ℝ := ∑ m, w.coeff m * Real.cos (w.angle m u)

/-- The squared length of a frequency on the scale of the smoothing. -/
def spread (s : κ → ℝ) (m : w.Index) : ℝ := ∑ k, (s k * w.freq m k)^2

/-- Smoothing by independent centered normal variables with standard deviations `s`. -/
def smooth (s : κ → ℝ) : Wave κ :=
  { w with coeff := fun m => w.coeff m * Real.exp (-w.spread s m / 2) }

/-- The derivative in one coordinate. -/
def slope (k : κ) : Wave κ :=
  { w with coeff := fun m => w.coeff m * w.freq m k
           phase := fun m => w.phase m + Real.pi / 2 }

theorem continuous_value : Continuous w.value :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (Real.continuous_cos.comp
    ((continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).add
      continuous_const))

theorem slope_value (k : κ) (u : κ → ℝ) :
    (w.slope k).value u = -∑ m, w.coeff m * w.freq m k * Real.sin (w.angle m u) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (w.slope k).angle m u = w.angle m u + Real.pi / 2 := by
    simp only [slope, angle, add_assoc]
  rw [h, Real.cos_add_pi_div_two]
  simp only [slope, mul_neg]

theorem hasDerivAt_value [DecidableEq κ] (k : κ) (u : κ → ℝ) (y : ℝ) :
    HasDerivAt (fun y => w.value (Function.update u k y))
      ((w.slope k).value (Function.update u k y)) y := by
  rw [slope_value, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h : HasDerivAt (fun y => w.angle m (Function.update u k y)) (w.freq m k) y := by
    have he (x : ℝ) : w.angle m (Function.update u k x) =
        w.freq m k * x + ((∑ l ∈ Finset.univ.erase k, w.freq m l * u l) + w.phase m) := by
      rw [angle, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    simp only [he]
    simpa using ((hasDerivAt_id' y).const_mul (w.freq m k)).add_const
      ((∑ l ∈ Finset.univ.erase k, w.freq m l * u l) + w.phase m)
  exact (h.cos.const_mul (w.coeff m)).congr_deriv (by ring)

theorem smooth_slope (s : κ → ℝ) (k : κ) (u : κ → ℝ) :
    ((w.smooth s).slope k).value u = ((w.slope k).smooth s).value u := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smooth, slope, spread, angle]
  ring

theorem smooth_smooth {s s' r : κ → ℝ} (h : ∀ k, r k ^ 2 = s k ^ 2 + s' k ^ 2) (u : κ → ℝ) :
    ((w.smooth s).smooth s').value u = (w.smooth r).value u := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : w.spread r m = w.spread s m + w.spread s' m := by
    simp only [spread, ← Finset.sum_add_distrib, mul_pow, h, add_mul]
  change w.coeff m * Real.exp (-w.spread s m / 2) * Real.exp (-w.spread s' m / 2) * _ =
    w.coeff m * Real.exp (-w.spread r m / 2) * _
  rw [he, mul_assoc (w.coeff m), ← Real.exp_add]
  congr 3
  ring

theorem smooth_zero (u : κ → ℝ) : (w.smooth 0).value u = w.value u := by
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [smooth, spread, angle]

/-- A bound which is uniform in the smoothing. -/
def mass : ℝ := ∑ m, |w.coeff m|

theorem abs_value_le (u : κ → ℝ) : |w.value u| ≤ w.mass :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

theorem slope_slope_value (k : κ) (u : κ → ℝ) :
    ((w.slope k).slope k).value u = -∑ m, w.coeff m * w.freq m k ^ 2 * Real.cos (w.angle m u) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have ha : ((w.slope k).slope k).angle m u = w.angle m u + Real.pi := by
    simp only [slope, angle]
    ring
  rw [ha, Real.cos_add_pi]
  simp only [slope]
  ring

/-- The derivative in the standard deviation of the smoothing. -/
theorem hasDerivAt_scale (u : κ → ℝ) (y : ℝ) :
    HasDerivAt (fun y => (w.smooth fun _ => y).value u)
      (y * ∑ k, (((w.smooth fun _ => y).slope k).slope k).value u) y := by
  have hs (m : w.Index) (x : ℝ) : w.spread (fun _ => x) m = x^2 * ∑ k, w.freq m k ^ 2 := by
    simp only [spread, mul_pow, Finset.mul_sum]
  have h : HasDerivAt (fun y => ∑ m, w.coeff m * Real.exp (-(y^2 * ∑ k, w.freq m k ^ 2) / 2) *
      Real.cos (w.angle m u))
      (∑ m, w.coeff m * (Real.exp (-(y^2 * ∑ k, w.freq m k ^ 2) / 2) *
        (-(y * ∑ k, w.freq m k ^ 2))) * Real.cos (w.angle m u)) y := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h0 : HasDerivAt (fun y => -(y^2 * ∑ k, w.freq m k ^ 2) / 2)
        (-(y * ∑ k, w.freq m k ^ 2)) y := by
      refine ((((hasDerivAt_pow 2 y).mul_const (∑ k, w.freq m k ^ 2)).neg).div_const 2).congr_deriv ?_
      push_cast
      ring
    exact (h0.exp.const_mul (w.coeff m)).mul_const _
  have hv : (fun y => (w.smooth fun _ => y).value u) = fun y => ∑ m, w.coeff m *
      Real.exp (-(y^2 * ∑ k, w.freq m k ^ 2) / 2) * Real.cos (w.angle m u) := by
    funext x
    simp only [← hs]
    rfl
  rw [hv]
  refine h.congr_deriv ?_
  have ha (k : κ) : (((w.smooth fun _ => y).slope k).slope k).value u =
      -∑ m, w.coeff m * Real.exp (-(y^2 * ∑ k, w.freq m k ^ 2) / 2) * w.freq m k ^ 2 *
        Real.cos (w.angle m u) := by
    rw [slope_slope_value]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ => ?_)
    rw [← hs m y]
    rfl
  simp only [ha, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem continuous_laplacian : Continuous fun p : ℝ × (κ → ℝ) =>
    ∑ k, (((w.smooth fun _ => p.1).slope k).slope k).value p.2 := by
  have hv (k : κ) (p : ℝ × (κ → ℝ)) : (((w.smooth fun _ => p.1).slope k).slope k).value p.2 =
      -∑ m, w.coeff m * Real.exp (-(∑ l, (p.1 * w.freq m l)^2) / 2) * w.freq m k ^ 2 *
        Real.cos (∑ l, w.freq m l * p.2 l + w.phase m) := slope_slope_value _ k p.2
  simp only [hv]
  fun_prop

end Wave

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
