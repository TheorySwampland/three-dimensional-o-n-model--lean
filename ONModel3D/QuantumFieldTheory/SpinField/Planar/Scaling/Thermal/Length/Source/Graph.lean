module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Step

/-! A single positive field is represented by a unit bond and a
variable squared radius at the ghost. Shrinking the latter leaves all
physical jumps and all original clocks unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped Topology

variable {V E : Type} [DecidableEq V] (G : Bridge.Graph V E)
  {t : ℝ} {q : V → ℝ}

abbrev added (b : V) := Weak.ghost G {b} (zero_le_one : (0:ℝ) ≤ 1)

def table (q : V → ℝ) (t : ℝ) : Option V → ℝ
  | none => t
  | some x => q x

omit [DecidableEq V] in
theorem table_nonneg (hq : 0 ≤ q) (ht : 0 ≤ t) : 0 ≤ table q t := by
  rintro (_|x)
  · exact ht
  · exact hq x

omit [DecidableEq V] in
theorem table_continuous (q : V → ℝ) : Continuous (table q) := by
  refine continuous_pi fun x => ?_
  cases x
  · exact continuous_id
  · exact continuous_const

omit [DecidableEq V] in
theorem table_erase (q : V → ℝ) (t : ℝ) : Weak.erase * table q t = table q 0 := by
  funext x
  cases x <;> simp [Weak.erase,table]

theorem table_update (q : V → ℝ) (t s : ℝ) (x : V) :
    Function.update (table q t) (some x) s = table (Function.update q x s) t := by
  funext i
  cases i with
  | none => simp [table]
  | some y =>
    by_cases hy : y = x
    · subst y; simp [table]
    · simp [table,hy]

variable [Fintype V] [Fintype E]

theorem vacuum_zero (q : V → ℝ) (b : V) :
    vacuum (added G b) (table q 0) = vacuum G q := by
  rw [← table_erase q 0,added,Weak.vacuum_erase]
  rfl

theorem response_zero (q : V → ℝ) (b x y : V) :
    response (added G b) (table q 0) (some x) (some y) = response G q x y := by
  rw [← table_erase q 0,added,Weak.response_erase]
  rfl

theorem vacuum_le (q : V → ℝ) (b : V) (ht : 0 ≤ t) :
    vacuum G q ≤ vacuum (added G b) (table q t) := by
  rw [← vacuum_zero G q b]
  apply vacuum_mono
  rintro (_|x)
  · exact ht
  · exact le_rfl

theorem jump (b : V) : (added G b).jump (some b) none = 1/2 := by
  rw [added,Weak.ghost_last]
  simp [Ring.Patch.field]

theorem other_jump (b : V) {x : Option V} (hx : x ≠ some b) :
    (added G b).jump none x = 0 := by
  cases x with
  | none =>
    rw [Prediction.jump_sum]
    simp [added,Weak.ghost,Fintype.sum_sum_type]
  | some x =>
    rw [Prediction.jump_symm,added,Weak.ghost_last]
    have he : x ≠ b := fun h => hx (congrArg some h)
    simp [Ring.Patch.field,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
