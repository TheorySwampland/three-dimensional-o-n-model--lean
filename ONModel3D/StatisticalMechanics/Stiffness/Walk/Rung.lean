module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Tower
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The weights of the growing boxes in the bound for the paths. They decay faster than
every power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Retain (stretch stretch_pos summable_stretch)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {β c ρ : ℝ} {B : Finset Site}

/-- The number of the sites in the box of radius d + 2. -/
def size (d : ℕ) : ℝ := (2 * ((d + 2 : ℕ) : ℝ) + 1) ^ 3

theorem card_le_size {l d : ℕ} (x : Site) (h : l ≤ d + 2) :
    ((move x (box l)).card : ℝ) ≤ size d := by
  rw [card_ball, size]
  gcongr

theorem one_le_size (d : ℕ) : 1 ≤ size d := one_le_pow₀ (by push_cast; linarith [d.cast_nonneg (α := ℝ)])

/-- The factor in all bounds. -/
def cost (β : ℝ) : ℝ := 1 + Real.exp (Real.pi / 2) * (6 * β) + Real.exp (Real.pi / 2)

section Size

variable {b : ℝ} (hβ : 0 ≤ β) (hB : (B.card : ℝ) ≤ b) (hb : 1 ≤ b)
include hB

omit hB in
theorem cost_pos (hβ : 0 ≤ β) : 0 < cost β := by unfold cost; positivity

theorem toll_le : toll B ≤ ENNReal.ofReal (Real.exp (Real.pi / 2) * b) := by
  rw [toll, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

include hβ hb

theorem factors_le : excess β B ≤ ENNReal.ofReal (cost β * b) ∧
    toll B ≤ ENNReal.ofReal (cost β * b) := by
  have hg := Real.exp_pos (Real.pi / 2)
  have h1 := toll_le hB
  have h0 : 0 ≤ b := zero_le_one.trans hb
  have h2 : 0 ≤ Real.exp (Real.pi / 2) * (6 * β) * b := by positivity
  have h3 : 0 ≤ Real.exp (Real.pi / 2) * b := by positivity
  constructor
  · refine (add_le_add le_rfl (mul_le_mul_left h1 _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold cost
    linarith
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold cost
    linarith

omit hβ in
theorem span_le : span B ≤ ENNReal.ofReal (3 * b) := by
  rw [span, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_left (show Real.pi / 2 ≤ 2 by linarith [Real.pi_le_four])
    (Nat.cast_nonneg (α := ℝ) B.card)
  linarith

end Size

/-- The weight of the exits from the box of radius d. -/
def rung (β C c ρ : ℝ) (d : ℕ) : ℝ :=
  3 * cost β * |C| * size d ^ 3 * stretch (c / 2) d +
    cost β * size d * stretch ((ρ - 1) * (c / 2)) d

theorem rung_nonneg (hβ : 0 ≤ β) (C c ρ : ℝ) (d : ℕ) : 0 ≤ rung β C c ρ d := by
  have h1 := cost_pos hβ
  have h2 := zero_le_one.trans (one_le_size d)
  have h3 := stretch_pos (c / 2) d
  have h4 := stretch_pos ((ρ - 1) * (c / 2)) d
  unfold rung
  positivity

theorem summable_rung (hβ : 0 ≤ β) (C : ℝ) (hc : 0 < c) (hρ : 1 < ρ) (m : ℕ) :
    Summable fun d : ℕ => (2 * ((d:ℝ) + 1) + 5) ^ m * rung β C c ρ d := by
  have h1 := (summable_stretch (half_pos hc) (m + 9)).mul_left (3 * cost β * |C|)
  have h2 := (summable_stretch (mul_pos (sub_pos.mpr hρ) (half_pos hc)) (m + 3)).mul_left (cost β)
  refine Summable.of_nonneg_of_le (fun d => mul_nonneg (by positivity) (rung_nonneg hβ C c ρ d))
    (fun d => ?_) (h1.add h2)
  have h3 := cost_pos hβ
  have h5 := stretch_pos (c / 2) d
  have h6 := stretch_pos ((ρ - 1) * (c / 2)) d
  have h4 : size d ≤ (2 * ((d:ℝ) + 1) + 5) ^ 3 := by
    unfold size
    push_cast
    gcongr ?_ ^ 3
    linarith
  have h0 := zero_le_one.trans (one_le_size d)
  set q := 2 * ((d:ℝ) + 1) + 5
  have hq : 0 ≤ q := by positivity
  calc q ^ m * rung β C c ρ d ≤ q ^ m * (3 * cost β * |C| * (q ^ 3) ^ 3 * stretch (c / 2) d +
        cost β * q ^ 3 * stretch ((ρ - 1) * (c / 2)) d) := by
          unfold rung
          gcongr
    _ = _ := by ring

/-- The weight of the box of radius d in the final bound. -/
def rungs (β C c ρ : ℝ) (d : ℕ) : ℝ :=
  rung β C c ρ d + if d = 0 then 2 + 3 * size 0 + cost β * size 0 else 0

theorem rungs_nonneg (hβ : 0 ≤ β) (C c ρ : ℝ) (d : ℕ) : 0 ≤ rungs β C c ρ d := by
  have h1 := cost_pos hβ
  have h2 := zero_le_one.trans (one_le_size 0)
  refine add_nonneg (rung_nonneg hβ C c ρ d) ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem summable_rungs (hβ : 0 ≤ β) (C : ℝ) (hc : 0 < c) (hρ : 1 < ρ) (m : ℕ) :
    Summable fun d : ℕ => (2 * ((d:ℝ) + 1) + 5) ^ m * rungs β C c ρ d := by
  have h1 : Summable fun d : ℕ => (2 * ((d:ℝ) + 1) + 5) ^ m *
      (if d = 0 then 2 + 3 * size 0 + cost β * size 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun d hd => by
      rw [ite_eq_right (by simpa using hd), mul_zero]
  exact ((summable_rung hβ C hc hρ m).add h1).congr fun d => (mul_add _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
