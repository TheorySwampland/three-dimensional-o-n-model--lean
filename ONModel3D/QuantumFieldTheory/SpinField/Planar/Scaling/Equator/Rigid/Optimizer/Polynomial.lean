module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Gain
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear and quadratic prices of genuine polynomial variations.
The quadratic estimate retains the zero at the center of the diameter.
Only a bound for the posterior is needed near the moving pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set MeasureTheory Complex Polynomial
open scoped Real

def direction (v : ℝ[X]) (r : ℝ) := -(aeval (rim r) v).im

def charge (v : ℝ[X]) (r : ℝ) := ‖aeval (rim r) v‖ ^ 2

def cross (P : ℝ → ℝ) (s c : ℝ) (v : ℝ[X]) (r : ℝ) :=
  P (s + top c r) * direction v r

def Uniform (v : ℝ[X]) (L : ℝ) :=
  0 ≤ L ∧ (∀ u ∈ Icc (-1 : ℝ) 1, v.eval u ^ 2 ≤ L * u ^ 2) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, charge v r ≤ L

variable {P : ℝ → ℝ} {v k : ℝ[X]} {L M : ℝ}

theorem charge_continuous (v : ℝ[X]) : Continuous (charge v) :=
  (v.continuous_aeval.comp continuous_rim).norm.pow 2

theorem direction_square (v : ℝ[X]) (r : ℝ) : direction v r ^ 2 ≤ charge v r := by
  rw [direction, neg_sq, charge]
  exact sq_le_sq.mpr ((abs_im_le_norm _).trans (le_abs_self _))

theorem uniform_price (hv : v.coeff 0 = 0) : ∃ L : ℝ, Uniform v L := by
  obtain ⟨A, ha⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    (v.divX.continuous.pow 2).continuousOn
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (charge_continuous v).continuousOn
  let L := max 0 (max A B)
  refine ⟨L, le_max_left _ _, fun u hu => ?_, fun r hr =>
    (hb (mem_image_of_mem _ hr)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have h₁ : X * v.divX = v := by simpa [hv] using X_mul_divX_add v
  have h₂ : v.divX.eval u ^ 2 ≤ L :=
    (ha (mem_image_of_mem _ hu)).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [← h₁, eval_mul, eval_X, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

theorem cross_square (hP : ∀ x, |P x| ≤ M) (s c : ℝ) (v : ℝ[X]) (r : ℝ) :
    cross P s c v r ^ 2 ≤ M ^ 2 * charge v r := by
  rw [cross, mul_pow]
  exact mul_le_mul (sq_le_sq.mpr ((hP _).trans (le_abs_self _))) (direction_square v r)
    (sq_nonneg _) (sq_nonneg _)

theorem price_nonneg (hP : ∀ x, |P x| ≤ M) (s c t : ℝ) (v : ℝ[X]) (r : ℝ) :
    0 ≤ 1 + 2*t*cross P s c v r + t^2*M^2*charge v r := by
  have hu := mul_le_mul_of_nonneg_left (cross_square hP s c v r) (sq_nonneg t)
  nlinarith only [hu, sq_nonneg (1 + t * cross P s c v r)]

private theorem cross_eq (hv : Represents k v) (P : ℝ → ℝ) (s c : ℝ) :
    EqOn (cross P s c v) (fun r => height r * k.eval r * P s - k.eval r * signal P s c r)
      (Ioo 0 1) := by
  intro r hr
  dsimp only
  rw [cross, direction, hv.2 _ (Ioo_subset_Icc_self hr), signal]
  ring

theorem Band.cross_integrable (h : Band P) (hv : Represents k v) (s c : ℝ) :
    IntegrableOn (cross P s c v) (Ioo 0 1) := by
  have hi : IntegrableOn (fun r => height r * k.eval r) (Ioo 0 1) :=
    (continuous_height.mul k.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact ((hi.mul_const (P s)).sub (h.signal_integrable s c k.continuous)).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => ((cross_eq hv P s c) hr).symm)

theorem Band.cross_integral (h : Band P) (hv : Represents k v) (s c : ℝ) :
    (∫ r in Ioo (0 : ℝ) 1, cross P s c v r) = π / 4 * v.coeff 1 * P s - gain P s k c := by
  have hi : IntegrableOn (fun r => height r * k.eval r) (Ioo 0 1) :=
    (continuous_height.mul k.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo (cross_eq hv P s c),
    integral_sub (hi.mul_const _) (h.signal_integrable s c k.continuous),
    integral_mul_const, hv.integral]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
