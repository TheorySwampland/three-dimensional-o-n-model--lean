module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Definition
import Mathlib.Tactic

/-! A unit site insertion has norm at most two in the cone. The real
part of a wall is unrestricted, while the imaginary part is controlled
by the amplitude of its single marked spin. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal

open LeeYang MeasureTheory
open Response (Z avg curve)

variable {I : Type*} [Fintype I] {N : ℕ+} {a j k : Fin N} {H : (I → Spin N) → ℝ}

omit [Fintype I] in
theorem abs_bias (i : I) (a : Fin N) (σ : I → Spin N) : |bias i a σ| ≤ 1 := by
  simpa only [bias, Real.norm_eq_abs, norm_eq_of_mem_sphere (σ i)] using
    PiLp.norm_apply_le (σ i).val a

omit [Fintype I] in
theorem continuous_wall (a j : Fin N) (S : Finset I) (b : ℝ) (y : I) (t : ℝ) :
    Continuous (Beam.wall a j S b y t) :=
  (Complex.continuous_ofReal.comp
    (continuous_finsetSum _ fun i _ => (continuous_bias i j).const_mul b)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_bias y a).const_mul t)))

omit [Fintype I] in
theorem wall_im (a j : Fin N) (S : Finset I) (b : ℝ) (y : I) {t : ℝ}
    (ht : |t| ≤ 1/4) (σ : I → Spin N) : |(Beam.wall a j S b y t σ).im| ≤ 1/4 := by
  rw [Beam.wall,Complex.sub_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,
    zero_sub,abs_neg,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias y a σ)).trans ht

theorem norm_beam (a : Fin N) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (σ : I → Spin N) :
    ‖signal a (beam d a) σ‖ ≤ ∑ i, d i := by
  rw [signal_projection,phase,ite_eq_left rfl,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,projection]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (hd i)]
  exact mul_le_of_le_one_right (hd i) (abs_bias i a σ)

theorem norm_site [DecidableEq I] (x : I) (haj : a ≠ j) {s : ℝ} (hs : |s| ≤ 1)
    (σ : I → Spin N) : ‖signal a (Beam.site x a j s) σ‖ ≤ 2 := by
  rw [Beam.signal_site x haj]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (abs_bias x a σ) ((mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_bias x j σ))).trans_eq
    (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal
