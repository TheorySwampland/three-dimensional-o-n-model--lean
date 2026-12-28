module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Polar

/-! Sending either center of a positive conjugated dilation to the
unit sphere gives the sharp symmetric translation form bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial


variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem half_bound (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (i : Fin 3) {ι : Type} [Fintype ι] (a : ι → Word) (c : ι → ℝ) :
    1 / 2 * |⟪combine a c (vector G Δ),
      combine a c (Word.P G Δ i) + combine a c (Word.K G Δ i)⟫| ≤
    ⟪combine a c (vector G Δ), combine a c (Word.D G Δ)⟫ := by
  have h₁ := Conjugate.boundary hc hb a c i (show (1 : ℝ) ^ 2 = 1 by norm_num)
  have h₂ := Conjugate.boundary hc hb a c i (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  rw [one_mul] at h₁
  rw [neg_one_mul] at h₂
  have h := abs_le.mpr ⟨neg_le.mp h₂, h₁⟩
  linarith only [h]

theorem transverse_bound (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    Transverse G Δ :=
  fun i => ⟨1 / 2, by norm_num, fun a c => half_bound hc hb i a c⟩

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
