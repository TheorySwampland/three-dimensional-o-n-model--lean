module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom

/-! Reflection through the coordinate plane gives the exact mesh
set for the opposite open cube, without a boundary enlargement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior

open Critical Scaling MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

private theorem involutive (x : Site) : axisReflection 0 0 (axisReflection 0 0 x) = x := by
  simp only [axisReflection, Function.update_idem, Function.update_self, sub_sub_cancel,
    Function.update_eq_self]

theorem reflected (a : Spacing) :
    axisReflection 0 0 '' (location a ⁻¹' cube) = location a ⁻¹' region := by
  have he (x : Site) : location a (axisReflection 0 0 x) ∈ cube ↔ location a x ∈ region := by
    simp [cube, region, location, axisReflection, neg_lt_neg_iff]
    exact and_left_comm
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change location a (axisReflection 0 0 y) ∈ region
    rw [← he, involutive]
    exact hy
  exact fun hx => ⟨axisReflection 0 0 x, (he x).mpr hx, involutive x⟩

theorem local_lattice {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) {Y : Field 2 → ℝ} (h : Measurable[Magnetic.info region] Y) :
    DependsOn (fun σ => Y (Mesh.field S z a σ)) (axisReflection 0 0 '' (location a ⁻¹' cube)) := by
  rw [reflected]
  exact Magnetic.local_lattice hS z a h

theorem depends {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) {Y : Field 2 → ℝ} (h : Cylinder region Y) :
    DependsOn (fun σ => Y (Mesh.field S z a σ)) (axisReflection 0 0 '' (location a ⁻¹' cube)) :=
  local_lattice hS z a h.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Exterior
