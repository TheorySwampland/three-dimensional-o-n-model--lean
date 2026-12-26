module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample.Basic

/-! Sampling preserves the number of each sign of the magnetic word.
Thus the spin normalization can be put inside both finite averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose)

theorem sample_map_atom (p : List Site) (f : List Site → ℝ) : sample (p.map atom) f = f p := by
  induction p generalizing f with
  | nil => rfl
  | cons i p ih => rw [List.map_cons, sample_atom, ih]

theorem table_sample (ν : State) (z : UnitFn) (n : ℕ) (P N : List Dose) :
    (table ν z n P N).re = sample P (fun p => sample N (fun q => site ν z n p q)) := by
  rw [table_re, lattice_sample, ← sample_const_mul]
  apply sample_congr
  intro p hp
  rw [← sample_const_mul]
  apply sample_congr
  intro q hq
  rw [site, hp.length_eq, hq.length_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
