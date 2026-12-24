module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transfer
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
import ONModel3D.StatisticalMechanics.Stiffness.Retain.Rare
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The average of the conditional means over a box is below half of the mean only
with a probability exponentially small in the size of the box, from the
sub-Gaussian bound of the ordered phase, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory PhaseDiagram
open Color (amplitude height)
open Frozen (IsSignal rows meanSum)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : Spin N}

/-- The sum of the conditional means over a box is low. -/
def lowSum (β : ℝ) (p : SpinSpace N) (h : ℝ) (U : Finset Site) : Set (SpinConfiguration N) :=
  {σ | ∑ x ∈ U, height β 0 (amplitude p σ) x ≤ U.card * (h / 2)}

theorem measurableSet_lowSum (hβ : 0 ≤ β) (u : Spin N) (h : ℝ) (U : Finset Site) :
    MeasurableSet (lowSum β u.val h U) :=
  measurableSet_le (Finset.measurable_sum _ fun x _ => Color.measurable_height hβ 0 u x)
    measurable_const

theorem exists_low (hβ : 0 < β) (hν : IsPhase β ν) (hu : 0 < ⟪u.val, magnetization ν⟫_ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (R : ℕ), 1 ≤ R → ∀ c : Site,
      ν.toMeasure.real (lowSum β u.val ⟪u.val, magnetization ν⟫_ℝ (move c (box R))) ≤
        Real.exp (-(b * R)) := by
  obtain ⟨C, hC, hs⟩ := Retain.phase_signal hβ hν hu
  set h := ⟪u.val, magnetization ν⟫_ℝ
  have hK := Scalar.spreadEnergy_pos
  refine ⟨h ^ 2 / (16 * C * Scalar.spreadEnergy), by positivity, fun R hR c => ?_⟩
  set U := move c (box R) with hU
  have hl := Scalar.SpreadAt.leaf (p := c) (c := c) hR (by simp)
  have hcell : Scalar.cells R {c} = U := by simp [Scalar.cells, hU]
  have hne : U.Nonempty := ⟨c, hcell ▸ Scalar.center_mem_cells R (Finset.mem_singleton_self c)⟩
  have hR0 := Frozen.rows_pos hne
  have hrow : rows U ≤ U.card * (Scalar.spreadEnergy * (R:ℝ) ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [← hcell] at hx ⊢
    exact hl.subfamily subset_rfl hx
  have hcard : (R:ℝ) ^ 3 ≤ U.card := by
    rw [hU, move, Finset.card_map, Pressure.box_card]
    push_cast
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
    linarith only [(Nat.cast_nonneg R : (0:ℝ) ≤ R)]
  set n : ℝ := (U.card : ℝ)
  have hn0 : 0 < n := Nat.cast_pos.mpr hne.card_pos
  have hr0 : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hm := hs.mean_le hβ.le U (t := h * n / (4 * C * rows U)) (by positivity)
  refine le_trans ?_ (hm.trans (Real.exp_le_exp.mpr ?_))
  · have he : {σ | meanSum β 0 (amplitude u.val σ) U h ≤ -(U.card * (h / 2))} = lowSum β u.val h U := by
      ext σ
      simp only [Set.mem_ofPred_eq, lowSum, Retain.meanSum_eq]
      constructor <;> intro h1 <;> linarith only [h1]
    rw [← integral_indicator_one (measurableSet_lowSum hβ.le u h U), ← he]
    exact le_of_eq rfl
  · have h1 : -(h * n / (4 * C * rows U) * (n * (h / 2))) + C * (h * n / (4 * C * rows U)) ^ 2 * rows U =
        -(h ^ 2 * n ^ 2 / (16 * C * rows U)) := by field_simp; ring
    rw [h1, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc
      _ = h ^ 2 * (R * rows U) / Scalar.spreadEnergy := by field_simp
      _ ≤ h ^ 2 * (R * (n * (Scalar.spreadEnergy * (R:ℝ) ^ 2))) / Scalar.spreadEnergy := by gcongr
      _ = h ^ 2 * ((R:ℝ) ^ 3 * n) := by field_simp
      _ ≤ h ^ 2 * (n * n) := by gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
