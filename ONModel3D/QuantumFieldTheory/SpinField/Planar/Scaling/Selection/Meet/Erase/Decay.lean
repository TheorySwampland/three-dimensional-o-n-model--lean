module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Protected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Radius
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive spatial correlation exponent on the actual letter law
gives geometric time mixing on the real conditional prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Reference Reading Reading.Orbit Finset

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {d : ℕ} {B κ r : ℝ}

/-- The integer d specifies a positive spatial exponent. The input
radius and the protected radius vary independently. -/
def Mixing (hk : K.push q = q) (d : ℕ) (B : ℝ) :=
  ∀ n R : ℕ, 0 < R → Outside hk (cubes.box n) (box (R^d)) (B*((n+1:ℝ)*(R:ℝ)⁻¹))

theorem Mixing.bound (hm : Mixing hk d B) (h : Private K) (hB : 0 ≤ B)
    (hf : Floor K κ) (hκ : 0 < κ) (hu : κ < 1)
    (hr : 0 < r) (hr' : r < 1) (he : 1-κ = r^(d*3+1))
    (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) :
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ‖centered hk (t+1) f‖ ≤ (Real.exp (price κ d) * price κ d + B) *
      ((n+1:ℝ)*r^t) * ‖f‖ := by
  intro f
  have hp := price_pos hκ d
  have hh := sub_pos.mpr hu
  have hx := expense (by positivity) hr hr' hp.le (volume hκ hr hr' he t)
  refine (estimate hk h hf hκ hu (by positivity) (hm n _ (radius_pos hr t)) a t).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [add_mul (Real.exp (price κ d) * price κ d)]
  apply add_le_add
  · exact hx.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (pow_pos hr t).le (by simp)) (by positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (radius_lower hr t) (by positivity)) hB

theorem Mixing.temporal (hm : Mixing hk d B) (h : Private K) (hB : 0 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ Temporal hk r C := by
  obtain ⟨κ,hκ,hu,hf⟩ := floor K
  obtain ⟨r,hr,hr',he⟩ := choose hκ hu d
  let P := Real.exp (price κ d) * price κ d + B
  let C := max (1 + ‖(Hilbert.tests q).one‖) (P/r)
  have hC : 1 + ‖(Hilbert.tests q).one‖ ≤ C := le_max_left _ _
  have hC' : 0 ≤ C := le_trans (by positivity) hC
  refine ⟨r,C,hr,hr',hC',?_⟩
  intro t n a f
  cases t with
  | zero =>
    refine (rough hk 0 f).trans (mul_le_mul_of_nonneg_right (hC.trans ?_) (norm_nonneg _))
    rw [pow_zero,mul_one]
    exact le_mul_of_one_le_right hC' (by simp)
  | succ t =>
    have hu' : P ≤ C*r := (div_le_iff₀ hr).mp (le_max_right _ _)
    refine (hm.bound h hB hf hκ hu hr hr' he t n a).trans ?_
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hu' (by positivity)).trans_eq ?_) (norm_nonneg _)
    rw [pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
