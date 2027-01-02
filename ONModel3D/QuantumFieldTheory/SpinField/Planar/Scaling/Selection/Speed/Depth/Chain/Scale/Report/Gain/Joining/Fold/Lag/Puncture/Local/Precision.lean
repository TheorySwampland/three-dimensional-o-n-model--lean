module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed exponential budget absorbs either finitely many original legs or a single moving insertion. The remaining precision pays for one error per gate and one later crop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Real

variable {τ H C E : ℝ} {M n j k : ℕ}

structure Precision (H τ : ℝ) (n k M j : ℕ) (E : ℝ) : Prop where
  one : 1 ≤ exp (E*j)
  single : exp (H*j) ≤ exp (E*j)^2
  product : exp (H*j)^n ≤ exp (E*j)^2
  envelope : (k+1:ℝ)*exp (τ/2*j) ≤ exp (E*j)/2
  small : (j+2:ℝ) * (exp (E*j)^2)⁻¹ ≤ exp (-((M:ℝ)+1)*j)
  crop : exp (-((M:ℝ)+1)*j) + exp (-((M:ℝ)+1)*j) ≤ exp (-(M:ℝ)*j)

theorem precision (C H τ : ℝ) (n k M : ℕ) :
    ∃ E : ℝ, C ≤ E+E ∧ ∀ᶠ j : ℕ in atTop, Precision H τ n k M j E := by
  let E := max (max C H) (max (n*H) (max (1+τ/2) ((M:ℝ)+2)))
  have hC : C ≤ E := (le_max_left ..).trans (le_max_left ..)
  have hH : H ≤ E := (le_max_right ..).trans (le_max_left ..)
  have hn : n*H ≤ E := (le_max_left ..).trans (le_max_right ..)
  have hτ : 1+τ/2 ≤ E := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hM : (M:ℝ)+2 ≤ E := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have he : 0 ≤ E := by linarith only [hM,Nat.cast_nonneg (α := ℝ) M]
  refine ⟨E,hC.trans (le_add_of_nonneg_right he),?_⟩
  filter_upwards [eventually_ge_atTop 1,TreeJet.Leaf.absorb one_pos (2*(k+1:ℝ))]
    with j hj hk
  have hp : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have hj₀ := zero_le_one.trans hp
  have ha := one_le_exp_iff.mpr (mul_nonneg he hj₀)
  have hq : exp (E*j) ≤ exp (E*j)^2 := le_self_pow₀ ha two_ne_zero
  refine ⟨ha,(exp_le_exp.mpr (mul_le_mul_of_nonneg_right hH hj₀)).trans hq,?_,?_,?_,?_⟩
  · rw [← exp_natCast_mul,← mul_assoc]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hj₀)).trans hq
  · rw [le_div_iff₀ (by norm_num),mul_comm _ 2,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
    rw [← Real.exp_add,← add_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right hτ hj₀
  · have hs : (j+2:ℝ) ≤ exp (2*(j:ℝ)) := (show (j+2:ℝ) ≤ 2*j+1 by
      linarith only [hp]).trans (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (exp (E*j)^2)⁻¹)).trans ?_
    rw [sq,← Real.exp_add,← exp_neg,← Real.exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hM hj₀,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hj₀,hj₀]
  have hs : (2:ℝ) ≤ exp j := (show (2:ℝ) ≤ j+1 by linarith only [hp]).trans (add_one_le_exp _)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Precision.error (h : Precision H τ n k M j E) :
    (exp (E*j)^2)⁻¹ ≤ exp (-(M:ℝ)*j) :=
  (le_mul_of_one_le_left (by positivity : 0 ≤ (exp (E*j)^2)⁻¹)
    (show (1:ℝ) ≤ j+2 by linarith only [Nat.cast_nonneg (α := ℝ) j])).trans
    (h.small.trans ((le_add_of_nonneg_right (exp_pos _).le).trans h.crop))

theorem Precision.total (h : Precision H τ n k M j E) :
    j * (exp (E*j)^2)⁻¹ ≤ exp (-(M:ℝ)*j) :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) (by positivity :
    0 ≤ (exp (E*j)^2)⁻¹)).trans
    (h.small.trans ((le_add_of_nonneg_right (exp_pos _).le).trans h.crop))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
