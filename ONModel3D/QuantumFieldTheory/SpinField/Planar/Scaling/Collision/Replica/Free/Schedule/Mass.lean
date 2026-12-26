module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Separate.Mass

/-! Absolute comparison, positivity and vacuum bounds on a pair of free
states. All restrictions use the same volume, including the two doses
in the product of the masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν) {v w : Dose}
include hν

theorem mass_neg (v : Dose) : mass ν (-v) = mass ν v :=
  tendsto_nhds_unique (tendsto_mass hν (-v))
    ((tendsto_mass hν v).congr fun Λ => (Replica.mass_neg (graph Λ) (field Λ v)).symm)

theorem mass_abs_eq (hw : 0 ≤ w ∨ w ≤ 0) : mass ν |w| = mass ν w := by
  rcases hw with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_nonpos hw, mass_neg hν]

theorem mass_mul_le (v w : Dose) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    mass ν v * mass ν w ≤ mass ν (v+w) :=
  le_of_tendsto_of_tendsto ((tendsto_mass hν v).mul (tendsto_mass hν w))
    (tendsto_mass hν (v+w)) (.of_forall fun Λ =>
      Replica.mass_mul_le (graph Λ) _ _ (field_nonneg Λ hv) (field_nonneg Λ hw))

theorem one_le_mass (hv : 0 ≤ v) : 1 ≤ mass ν v :=
  ge_of_tendsto (tendsto_mass hν v) (.of_forall fun Λ =>
    Replica.one_le_mass (graph Λ) (field_nonneg Λ hv))

theorem mass_mono (hv : 0 ≤ v) (h : v ≤ w) : mass ν v ≤ mass ν w :=
  le_of_tendsto_of_tendsto (tendsto_mass hν v) (tendsto_mass hν w)
    (.of_forall fun Λ => Replica.mass_mono (graph Λ) (field_nonneg Λ hv) (fun i => h i.val))

theorem physical_nonneg (hv : 0 ≤ v) (P N : Legs) : 0 ≤ physical ν v P N :=
  ge_of_tendsto (tendsto_physical hν v P N) (.of_forall fun Λ =>
    Replica.physical_nonneg (graph Λ) (field_nonneg Λ hv) _ _)

theorem physical_le_mass (hv : 0 ≤ v) (P N : Legs) :
    physical ν v P N ≤ mass ν v :=
  le_of_tendsto_of_tendsto (tendsto_physical hν v P N) (tendsto_mass hν v)
    (.of_forall fun Λ => Replica.physical_le_mass (graph Λ) (field_nonneg Λ hv) _ _)

theorem physical_mono (hv : 0 ≤ v) (h : v ≤ w) (P N : Legs) :
    physical ν v P N ≤ physical ν w P N :=
  le_of_tendsto_of_tendsto (tendsto_physical hν v P N) (tendsto_physical hν w P N)
    (.of_forall fun Λ => Replica.physical_mono (graph Λ) (field_nonneg Λ hv)
      (fun i => h i.val) _ _)

theorem abs_physical_le (v : Dose) (P N : Legs) :
    |physical ν v P N| ≤ physical ν |v| P N :=
  le_of_tendsto_of_tendsto (tendsto_physical hν v P N).abs (tendsto_physical hν |v| P N)
    (.of_forall fun Λ => Replica.abs_physical_le (graph Λ) (field Λ v) _ _)

theorem abs_mass_le (v : Dose) : |mass ν v| ≤ mass ν |v| :=
  abs_physical_le hν v [] []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
