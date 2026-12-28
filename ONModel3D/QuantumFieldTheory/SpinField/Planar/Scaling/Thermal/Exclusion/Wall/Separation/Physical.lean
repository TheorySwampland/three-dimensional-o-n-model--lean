module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Placed

/-! A true point-pair preparation on opposite sides of a lattice
coordinate plane has both conditional redraws, after normalization
by the actual total mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open StatisticalMechanics.Stiffness.Markov
open MeasureTheory

variable {i : Fin 3} {c : ℤ} {p : Pair}

theorem physical_sides (E : Set Site) (hn : fieldMeasure p ≠ 0)
    (hp : Placed (lower i c) (upper i c) (fieldMeasure p).toMeasure) :
    Side (lower i c) (upper i c) E (normalizedLaw (fieldMeasure p)).toMeasure ∧
      Side (upper i c) (lower i c) E (normalizedLaw (fieldMeasure p)).toMeasure := by
  have hd : level i c ⊆ lower i c ∩ upper i c :=
    fun _ h => ⟨le_of_eq h,ge_of_eq h⟩
  exact ⟨(hp.side (reset_lower i c) hd).normalized hn,
    (hp.flip.side (reset_upper i c) (hd.trans (Set.inter_comm ..).le)).normalized hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
