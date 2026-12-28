module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Pinch

/-! # Compressed heat on the actual magnetic layer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open NonGaussian
open scoped InnerProductSpace
open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

variable {ν : Grid.Law} {a j k : Fin 3} {L : Spectrum.Layer ν a H}
    {D : Modes K C R} {π : Rep K H} {A γ η : ℝ}

/-- The full-space sandwich descends to the low-energy subspace with
the same constant, simultaneously in both colors. -/
theorem Pinch.Rows.cut {B : ℝ} (h : Pinch.Rows ν B) (hν : IsFreeBoundaryState betaChi ν)
    (hB : 0 < B) (L : Spectrum.Layer ν a H) (hcut : Spectrum.Cut L j k D π) :
    Magnetic ν (Real.sqrt (2*B)) (D.heat π) L.M := by
  have hm := h.magnetic hν hB L.dense L.T_positive.isSelfAdjoint L.M_star L.realizes
  exact hm.compress D π hcut.heat_left hcut.heat_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
