module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Scale

/-! Both absolute and relative changes of the selected terminal are
controlled after replacing its radius history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable {P Q : Side E → Row m} {i : Side E}

theorem record_valid (G : Graph N V E) (Δ : ℝ) (x : World N V E m) :
    Valid (record G Δ x) :=
  fun _ => ⟨norm_nonneg _, fun _ => norm_nonneg _⟩

theorem Valid.last (h : Valid P) (i : Side E) : 0 ≤ Polar.last (P i).T := by
  unfold Polar.last
  split
  · exact (h i).2 _
  · exact zero_le_one

theorem terminal_nonneg (hp : Valid P) (hq : Valid Q) : 0 ≤ terminal P Q :=
  fun j => mul_nonneg (hp j).1 (hq.last j)

theorem rate_nonneg (hΔ : 0 < Δ) (hp : Valid P) : 0 ≤ rate Δ P :=
  fun a => Polar.rate_nonneg hΔ.le (hp a.1).2 a.2

variable {M : ℕ}

theorem Change.abs_terminal (h : Change b C δ M (P i) (Q i)) (hq : Valid Q) :
    |terminal P Q i - terminal Q Q i| ≤ 32 := by
  rw [terminal, terminal, ← sub_mul, abs_mul, abs_of_nonneg (hq.last i)]
  exact (mul_le_mul h.drift h.safe'.last.2 (hq.last i) (by norm_num : (0:ℝ) ≤ 16)).trans_eq
    (by norm_num)

theorem Change.relative (h : Change b C δ M (P i) (Q i)) (a : Scale m Δ b C δ)
    (hp : Valid P) (hq : Valid Q) :
    terminal P Q i ≤ terminal Q Q i * Real.exp δ := by
  have hu : (P i).α ≤ (Q i).α * Real.exp δ := by
    refine (le_mul_of_one_le_right (hp i).1 a.sqrt_lower).trans ?_
    rw [← mul_assoc, mul_comm (P i).α]
    exact mul_le_mul_of_nonneg_right h.keep (Real.exp_pos _).le
  rw [terminal, terminal, mul_right_comm (Q i).α]
  exact mul_le_mul_of_nonneg_right hu (hq.last i)

theorem Change.mixed_le (h : Change b C δ M (P i) (Q i)) (hp : Valid P) :
    terminal P Q i ≤ 2*C := by
  rw [terminal, mul_comm]
  exact mul_le_mul h.safe'.last.2 h.upper (hp i).1
    zero_le_two

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
