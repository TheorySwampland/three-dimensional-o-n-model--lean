module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Residual
import Mathlib.Tactic

/-! The local field excludes the spin being integrated. Its size and dependence set are uniform in the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}


def source (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  h + ∑ j, edge β p i j * val j σ ε

def rest (i : T) (σ : T → Spin N) (ε : T → ℤˣ) := total σ ε - val i σ ε

def score (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) (σ : T → Spin N)
    (ε : T → ℤˣ) := -(σ i).val c * (bit i ε * source β p h i σ ε)

def drift (c : Fin N) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  2 * (axis σ i * along c σ - (σ i).val c * (bit i ε * total σ ε)) / Fintype.card T

theorem source_le (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (i : T)
    (σ : T → Spin N) (ε : T → ℤˣ) : |source β p h i σ ε| ≤ scale β := by
  refine (abs_add_le _ _).trans (add_le_add hh ((abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (edge_sum hb p i))))
  exact sum_le_sum fun j _ => by
    rw [abs_mul, abs_of_nonneg (edge_nonneg hb p i j)]
    exact mul_le_of_le_one_right (edge_nonneg hb p i j) (val_le _ _ _)

theorem continuous_source (β : ℝ) (p : Site →+ T) (h : ℝ) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => source β p h i σ ε :=
  continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_val j ε))

theorem source_reading (N : ℕ+) (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (i : T) :
    Reading (source (N := N) β p h i) (near p i) (scale β) := by
  refine ⟨continuous_source _ _ _ _, fun σ => ⟨source_le hb hh p i σ, fun ε δ hδ => ?_⟩⟩
  rw [source, source]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  by_cases hj : j ∈ near p i
  · rw [val, val, bit, bit, hδ j hj]
  · rw [edge_zero β hj, zero_mul, zero_mul]

theorem continuous_score (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ => score β p h c i σ ε :=
  (by fun_prop : Continuous fun σ : T → Spin N => -(σ i).val c).mul
    (continuous_const.mul (continuous_source β p h i ε))

theorem score_reading (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T) (c : Fin N) (i : T) :
    Reading (score β p h c i) (near p i) (scale β) := by
  refine ⟨continuous_score _ _ _ _ _, fun σ => ⟨fun ε => ?_, fun ε δ hδ => ?_⟩⟩
  · rw [score, abs_mul, abs_neg, abs_mul, bit_abs, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spin_le _ _)).trans (source_le hb hh p i σ ε)
  · rw [score, score, bit, bit, hδ i (near_self p i),
      ((source_reading N hb hh p i).valid σ).read _ _ hδ]

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_rest (i : T) (ε : T → ℤˣ) :
    Continuous fun σ : T → Spin N => rest i σ ε :=
  (continuous_total ε).sub (continuous_val i ε)

omit [AddCommGroup T] in
theorem rest_eq (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    rest i σ ε = ∑ j ∈ univ.erase i, val j σ ε := by
  rw [rest, total, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]

omit [AddCommGroup T] in
theorem rest_le (i : T) (σ : T → Spin N) (ε : T → ℤˣ) : |rest i σ ε| ≤ Fintype.card T := by
  rw [rest_eq]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => val_le j σ ε).trans
    (by simp))

omit [AddCommGroup T] [DecidableEq T] in
theorem continuous_drift (c : Fin N) (i : T) (ε : T → ℤˣ) :
    Continuous fun σ => drift c i σ ε := by
  have hc := continuous_along (I := T) c
  have ht := continuous_total (N := N) ε
  unfold drift axis
  fun_prop

omit [DecidableEq T] in
theorem drift_le (c : Fin N) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |drift c i σ ε| ≤ 4 := by
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  rw [drift, abs_div, abs_of_pos hv, div_le_iff₀ hv, abs_mul, abs_two]
  have hl := (mul_le_of_le_one_left (abs_nonneg (along c σ)) (spin_le (σ i) 0)).trans (along_le _ _)
  have hr := (mul_le_of_le_one_left (abs_nonneg (total σ ε)) (spin_le (σ i) c)).trans (total_le _ _)
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two).trans ?_
  rw [abs_mul, abs_mul, abs_mul, bit_abs, one_mul]
  unfold axis
  linarith only [hl,hr]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
