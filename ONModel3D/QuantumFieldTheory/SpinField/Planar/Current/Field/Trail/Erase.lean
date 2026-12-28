module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Neutral
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-! The two direct lines can be estimated after removing the field.
The angular partition lattice inequality compares the terminal weights
on the entire physical cube in a single step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average
open Rotor (extend extend_one extend_nonneg extend_mono)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

/-- Remove only the field. All physical edges stay unchanged. -/
def erase : Rotor V E := { R with f := 0, field := fun _ => le_rfl }

private def mask : Option V → ℝ
  | none => 0
  | some _ => 1

omit [DecidableEq V] in
private theorem erase_eq (q : V → ℝ) :
    (erase R).Z q = vacuum R.graph (mask * extend q) := by
  have he : (erase R).graph.weaken (extend q) = R.graph.weaken (mask * extend q) := by
    funext e
    cases e <;> simp [Graph.weaken,Rotor.graph,Rotor.rate,erase,mask]
  rw [Rotor.Z,vacuum,vacuum,he]
  rfl

omit [DecidableEq V] in
theorem partition_compare :
    (erase R).Z 1 • partition R ≤ R.Z 1 • partition (erase R) := by
  have hn : 0 ≤ (mask : Option V → ℝ) := by rintro (_|x) <;> first | exact le_rfl | exact zero_le_one
  have hu : (mask : Option V → ℝ) ≤ 1 := by rintro (_|x) <;> first | exact le_rfl | exact zero_le_one
  intro q
  have ht := Prediction.vacuum_cross R.graph hn hu (extend_nonneg q.property.1)
    ((extend_mono q.property.2).trans_eq extend_one)
  change ((erase R).Z 1 • partition R) q ≤ (R.Z 1 • partition (erase R)) q
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    partition_apply,partition_apply,erase_eq,erase_eq,extend_one,mul_one,
    Rotor.Z,Rotor.Z,extend_one,mul_comm,mul_comm (vacuum R.graph 1)]
  exact ht

theorem direct_compare (x y : V) : direct R x y ≤ direct (erase R) x y := by
  have ht := line_mono R x y (line_mono R x y (partition_compare R))
  simp only [map_smul] at ht
  have he : (erase R).Z 1 * line R.base x y (line R.base x y (partition R)) full ≤
      R.Z 1 * line R.base x y (line R.base x y (partition (erase R))) full := ht full
  rw [direct,direct,div_le_div_iff₀ (R.Z_pos 1) ((erase R).Z_pos 1)]
  have hb : (erase R).base = R.base := rfl
  rw [hb]
  linarith only [he]

theorem direct_le_neutral (x y : V) : direct R x y ≤ neutral R x y := by
  have hs : 0 ≤ disjoint R x y := div_nonneg
    (endAt_nonneg R x (endAt_nonneg R x (endAt_nonneg R y
      (endAt_nonneg R y (partition_nonneg R)))) full) (R.Z_pos 1).le
  rw [neutral_split]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (expectation_nonneg R (mul_nonneg (time_nonneg x) (time_nonneg y)))) hs

/-- The full neutral charge is paid for by its zero-field counterpart,
the second moment on one ordered field path, and two independent one-site
harmonics. This also holds when the two labels coincide. -/
theorem neutral_comparison (x y : V) :
    neutral R x y ≤ neutral (erase R) x y + expectation R (time x * time y) +
      R.moment x 2 * R.moment y 2 := by
  rw [neutral_split]
  exact add_le_add (add_le_add
    ((direct_compare R x y).trans (direct_le_neutral (erase R) x y)) le_rfl)
    (disjoint_upper R x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
