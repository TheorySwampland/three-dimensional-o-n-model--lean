module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial

/-! The two positive spatial displacements of a sampled moving operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory
open NonGaussian (betaChi)
open Light.Plane (Whole)
open Recovery.Plane.Cone (spatial)

def along (i j : ℕ) : Site :=
  Pi.single 1 (2*(i : ℤ)) + Pi.single 2 (2*(j : ℤ))

@[simp] theorem along_zero (i j : ℕ) : along i j 0 = 0 := by simp [along]

@[simp] theorem along_one (i j : ℕ) : along i j 1 = 2*(i : ℤ) := by simp [along]

@[simp] theorem along_two (i j : ℕ) : along i j 2 = 2*(j : ℤ) := by simp [along]

def carried {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (P : Whole ν →L[ℂ] Whole ν) (i j : ℕ) : Whole ν →L[ℂ] Whole ν :=
  spatial hν (along i j) (along_zero i j) * P *
    spatial hν (-(along i j)) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
