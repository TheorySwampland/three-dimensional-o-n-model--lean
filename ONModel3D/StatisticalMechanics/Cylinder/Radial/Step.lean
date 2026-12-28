module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Center
import Mathlib.Tactic

/-! A change by at most one unit of total field moves the center by at most a constant times the radial variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_pos)
open PhaseDiagram (PeriodicConfig torusMean torusLaw continuous_torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor fieldFactor_pos)
open Angle (delta)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

theorem exp_change {t A : ℝ} (hA : 0 ≤ A) (ht : t ≤ A) :
    |Real.exp t - 1| ≤ Real.exp A * |t| := by
  have h1 : 1 ≤ Real.exp A := Real.one_le_exp hA
  rw [abs_le]
  constructor
  · have hu := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    linarith only [hu, Real.add_one_le_exp t, neg_le_abs t]
  · have hu := Real.log_le_sub_one_of_pos (Real.exp_pos (-t))
    rw [Real.log_exp, Real.exp_neg] at hu
    have h2 := mul_le_mul_of_nonneg_left hu (Real.exp_pos t).le
    rw [mul_sub, mul_inv_cancel₀ (Real.exp_ne_zero t), mul_one, mul_neg] at h2
    exact (show Real.exp t - 1 ≤ Real.exp t * t by linarith).trans
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos t).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (abs_nonneg _)))

def Regular (N : ℕ+) (m A : ℝ) : Prop :=
  ∀ H K : ℝ, 0 ≤ H → 0 ≤ K → |K-H| ≤ 1 →
    ∀ x y : ℝ, m ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |Angle.weight N H K x y - 1| ≤ A * |y^2 - x^2|

theorem delta_le (N : ℕ+) {H K x y : ℝ} (hd : |K-H| ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |delta N H K y - delta N H K x| ≤ 2 := by
  have hu := abs_sub (delta N H K y) (delta N H K x)
  linarith only [hu, Angle.change_le N H K hy.1 hy.2, Angle.change_le N H K hx.1 hx.2,hd]

theorem regular (N : ℕ+) {m : ℝ} (hm : 0 < m) : ∃ A, 0 < A ∧ Regular N m A := by
  obtain ⟨C,hC,h⟩ := Angle.uniform_change N hm
  refine ⟨Real.exp 2 * C, by positivity, fun H K hH hK hd x y hx hx' hy hy' => ?_⟩
  have ht := delta_le N hd ⟨hm.le.trans hx, hx'⟩ ⟨hy,hy'⟩
  rw [mul_assoc]
  exact (exp_change zero_le_two (abs_le.mp ht).2).trans (mul_le_mul_of_nonneg_left
    (h H K hH hK hd x y hx hx' hy hy') (Real.exp_pos _).le)

variable {H K m A : ℝ}

theorem normal_lower (N : ℕ+) (β : ℝ) (p : Site →+ T) (hd : |K-H| ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-2) ≤ normal N β p H K x := by
  have hi := ((continuous_weight N H K x).comp (continuous_torusMean N T).norm)
    |>.integrable_of_hasCompactSupport (μ := law N β p H) (.of_compactSpace _)
  rw [← integral_weight]
  refine le_trans (le_of_eq (show Real.exp (-2) = ∫ _ : PeriodicConfig N T,
    Real.exp (-2) ∂law N β p H by simp)) (integral_mono (integrable_const _) hi fun σ => ?_)
  exact Real.exp_le_exp.mpr (abs_le.mp
    (delta_le N hd hx ⟨norm_nonneg (torusMean σ), Typical.mean_bound σ⟩)).1

theorem Regular.step (ha : Regular N m A) (β : ℝ) (p : Site →+ T)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hd : |K-H| ≤ 1) (hm : m ≤ radius N β p H) :
    |center N β p K - center N β p H| ≤ Real.exp 2 * A * spread N β p H := by
  let x := radius N β p H
  have hx := radius_mem N β p H
  have hn := normal_lower N β p hd hx
  have hi : Integrable (fun σ => A * (square σ - center N β p H)^2) (law N β p H) :=
    ((((continuous_square N T).sub continuous_const).pow 2).const_mul _)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mul_assoc, show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg,inv_inv], ← div_eq_inv_mul]
  apply (le_div_iff₀' (Real.exp_pos _)).mpr
  refine (mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans ?_
  rw [← abs_of_pos ((Real.exp_pos _).trans_le hn), ← abs_mul, ← weighted_diff, spread,
    ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with σ
  rw [Real.norm_eq_abs, abs_mul]
  have hu := ha H K hH hK hd _ _ hm hx.2 (norm_nonneg _) (Typical.mean_bound σ)
  rw [radius_sq] at hu
  refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq ?_
  unfold square
  rw [mul_left_comm, ← sq, sq_abs]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
