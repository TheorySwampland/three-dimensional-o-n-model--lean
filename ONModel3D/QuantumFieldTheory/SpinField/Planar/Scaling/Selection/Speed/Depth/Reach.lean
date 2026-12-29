module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Distance to a failed mesh cell, counting the origin as a boundary.
Each strictly interior cell supplies its full real-time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

/-- Distance from `n` to the nearest index where `P` fails, capped by `n`. -/
def reach (P : ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ m, Nat.dist n m = k ∧ (m = 0 ∨ ¬ P m) from
    ⟨Nat.dist n 0, 0, rfl, Or.inl rfl⟩)

theorem reach_witness (P : ℕ → Prop) (n : ℕ) :
    ∃ m, Nat.dist n m = reach P n ∧ (m = 0 ∨ ¬ P m) := by
  classical
  unfold reach
  exact Nat.find_spec (p := fun k => ∃ m, Nat.dist n m = k ∧ (m = 0 ∨ ¬ P m))
    ⟨Nat.dist n 0, 0, rfl, Or.inl rfl⟩

theorem reach_le_dist (P : ℕ → Prop) (n m : ℕ) (hm : m = 0 ∨ ¬ P m) :
    reach P n ≤ Nat.dist n m := by
  classical
  unfold reach
  exact Nat.find_min' _ ⟨m, rfl, hm⟩

theorem reach_le_index (P : ℕ → Prop) (n : ℕ) : reach P n ≤ n :=
  (reach_le_dist P n 0 (Or.inl rfl)).trans_eq (Nat.dist_zero_right n)

theorem reach_le (P : ℕ → Prop) (n m : ℕ) :
    reach P n ≤ Nat.dist n m + reach P m := by
  obtain ⟨i, hi, hb⟩ := reach_witness P m
  calc
    reach P n ≤ Nat.dist n i := reach_le_dist P n i hb
    _ ≤ Nat.dist n m + Nat.dist m i := Nat.dist.triangle_inequality n m i
    _ = Nat.dist n m + reach P m := congrArg (Nat.dist n m + ·) hi

theorem inside {P : ℕ → Prop} {n m : ℕ} (h : Nat.dist n m < reach P n) : P m := by
  by_contra hm
  exact (not_le_of_gt h) (reach_le_dist P n m (Or.inr hm))

/-- A mesh cell stays in the given set throughout its closed time interval. -/
def good {X : Type*} (Y : ℝ → X) (U : Set X) (s₀ ℓ : ℝ) (n : ℕ) : Prop :=
  ∀ t ∈ Set.Icc (time s₀ ℓ n) (time s₀ ℓ n + ℓ), Y t ∈ U

theorem time_inside {X : Type*} {Y : ℝ → X} {U : Set X} {s₀ ℓ t : ℝ} {n d : ℕ}
    (hℓ : 0 < ℓ) (hd : d < reach (good Y U s₀ ℓ) n)
    (ht : |t - time s₀ ℓ n| ≤ ℓ * d) : Y t ∈ U := by
  have hdn : d ≤ n := hd.le.trans (reach_le_index _ _)
  have ht' := abs_le.mp ht
  simp only [time] at ht'
  let x := (t - s₀) / ℓ
  have hl : ((n - d : ℕ) : ℝ) ≤ x := by
    change ((n - d : ℕ) : ℝ) ≤ (t - s₀) / ℓ
    rw [Nat.cast_sub hdn, le_div_iff₀' hℓ, mul_sub]
    linarith only [ht'.1]
  have hu : x ≤ ((n + d : ℕ) : ℝ) := by
    change (t - s₀) / ℓ ≤ ((n + d : ℕ) : ℝ)
    rw [Nat.cast_add, div_le_iff₀' hℓ, mul_add]
    linarith only [ht'.2]
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans hl
  have hm₁ : n - d ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hl
  have hm₂ : ⌊x⌋₊ ≤ n + d := Nat.floor_le_of_le hu
  have hm : Nat.dist n ⌊x⌋₊ ≤ d := by
    unfold Nat.dist
    omega
  have hg : good Y U s₀ ℓ ⌊x⌋₊ := inside (hm.trans_lt hd)
  have hleft := (le_div_iff₀' hℓ).mp (Nat.floor_le hx)
  have hright := (div_lt_iff₀' hℓ).mp (Nat.lt_floor_add_one x)
  refine hg t ⟨le_sub_iff_add_le'.mp hleft, ?_⟩
  simpa only [time, mul_add, mul_one, add_assoc] using (sub_lt_iff_lt_add'.mp hright).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
