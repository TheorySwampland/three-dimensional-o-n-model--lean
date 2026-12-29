module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Diagonal

/-! A diagonal keeps the same heated row, while its mesh accounts for the moving spatial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u v : ℕ → ℕ} {Q P Y : FieldLaw 2}
    {G : ℝ → ℝ} {s : ℕ → ℝ} {hs : ∀ i, 0 < s i} {hS : IsRawField S}
    {h : HeatedLimit ν S p T q u Q P}

theorem alignment (hd : Reheat.Diagonal hS h hs G v Y) :
    Aligned (h.lattice hS ∘ v) (fun i => ⟨_,hd.band i⟩)
      (fun i => Reheat.zoomMesh (s i) (hs i) (reciprocal (u (v i)) (h.pos (v i)))) s := by
  refine ⟨fun _ => rfl, fun i => ?_, h.strict.tendsto_atTop.comp hd.cofinal⟩
  simp only [Reheat.zoomMesh, Dilation.mesh, reciprocal, mul_inv, inv_inv, mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
