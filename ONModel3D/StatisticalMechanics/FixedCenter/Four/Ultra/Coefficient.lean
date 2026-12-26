module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Merge
import Mathlib.Tactic

/-! Comparing two copies after conditioning on their combined table gives the
ratio inequality for the prescribed-divergence partition functions. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Finset PhaseDiagram.XY
variable {A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
  {e : A → V × V} {r : A → ℝ}

def value (e : A → V × V) (r : A → ℝ) (z : V → ℤ) (m : A → ℕ) : ℝ :=
  if flux e m = z then Current.weight r m else 0

def coeff (e : A → V × V) (r : A → ℝ) (z : V → ℤ) : ℝ :=
  ∑' m, value e r z m

theorem value_nonneg (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (z : V → ℤ) (m : A → ℕ) :
    0 ≤ value e r z m := by
  unfold value
  split
  · exact Current.weight_nonneg hr m
  · exact le_rfl

theorem hasSum_coeff (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (z : V → ℤ) :
    HasSum (value e r z) (coeff e r z) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (value_nonneg e hr z) (fun m => ?_) (Current.summable_weight r)
  unfold value
  split
  · exact le_rfl
  · exact Current.weight_nonneg hr m

theorem coeff_nonneg (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (z : V → ℤ) :
    0 ≤ coeff e r z := tsum_nonneg (value_nonneg e hr z)

theorem coeff_pos (e : A → V × V) (hr : ∀ a, 0 ≤ r a) : 0 < coeff e r 0 :=
  (hasSum_coeff e hr 0).summable.tsum_pos (value_nonneg e hr 0) 0
    (by simp [value, flux_zero, Current.weight_zero])

omit [Fintype V] [DecidableEq V] in
private theorem pair_iff {a b x y : V → ℤ} :
    (a = x ∧ b = y) ↔ (a + b = x + y ∧ a - b = x - y) := by
  refine ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨hp, hm⟩
  constructor <;> ext i <;> have h := congrFun hp i <;> have g := congrFun hm i <;>
    simp only [Pi.add_apply, Pi.sub_apply] at h g <;> omega

private theorem pair_value (e : A → V × V) (r : A → ℝ) (x y : V → ℤ) (p : Tables A) :
    value e r x p.1 * value e r y p.2 =
      if flux e (p.1 + p.2) = x + y then
        Current.weight r p.1 * Current.weight r p.2 * readDiff e (x - y) p else 0 := by
  rw [value, value, flux_add, readDiff]
  have h := pair_iff (a := flux e p.1) (b := flux e p.2) (x := x) (y := y)
  split_ifs <;> simp <;> tauto

variable [DecidableEq A]

theorem hasSum_pair (e : A → V × V) (hr : ∀ a, 0 ≤ r a) (x y : V → ℤ) :
    HasSum (fun m => if flux e m = x + y then merged e r m (x - y) else 0)
      (coeff e r x * coeff e r y) := by
  have hx := hasSum_coeff e hr x
  have hy := hasSum_coeff e hr y
  have h := hx.mul hy (hx.summable.mul_of_nonneg hy.summable
    (value_nonneg e hr x) (value_nonneg e hr y))
  refine (h.tsum_fiberwise (fun p => p.1 + p.2)).congr_fun fun m => ?_
  have he : (fun p : Tables A => p.1 + p.2) ⁻¹' ({m} : Set (A → ℕ)) = ↑(splits m) :=
    Set.ext fun _ => mem_splits.symm
  rw [he]
  refine Eq.trans ?_ ((splits m).tsum_subtype (fun p => value e r x p.1 * value e r y p.2)).symm
  unfold merged
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [pair_value, mem_splits.mp hp]

theorem coeff_ratio (e : A → V × V) (hr : ∀ a, 0 ≤ r a) {x y : V}
    (hxy : x ≠ y) (n : ℕ) :
    coeff e r ((n + 2) • jump (x, y)) * coeff e r 0 ≤
      coeff e r ((n + 1) • jump (x, y)) * coeff e r (jump (x, y)) := by
  refine hasSum_le (fun m => ?_) (hasSum_pair e hr _ _) (hasSum_pair e hr _ _)
  have hp : (n + 1) • jump (x, y) + jump (x, y) = (n + 2) • jump (x, y) :=
    (succ_nsmul _ _).symm
  have hm : (n + 1) • jump (x, y) - jump (x, y) = n • jump (x, y) := by
    rw [succ_nsmul, add_sub_cancel_right]
  simp only [add_zero, sub_zero, hp, hm]
  split
  · exact merged_le e hr m hxy n
  · exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
