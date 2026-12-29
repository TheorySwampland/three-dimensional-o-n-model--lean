module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

/-! Directional derivatives along the ordered time shifts of the insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open QFTInfra.Foundation

def jet {n : ℕ} (y : Config 2 n) : ℕ → (Config 2 n → ℝ) → Config 2 n → ℝ
  | 0, g => g
  | k+1, g => fun x => fderiv ℝ (jet y k g) x y

def steps (n : ℕ) : Config 2 n := fun i => ((i.val : ℝ) + 1) • UniqueCFT.Diamond.time

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
end
