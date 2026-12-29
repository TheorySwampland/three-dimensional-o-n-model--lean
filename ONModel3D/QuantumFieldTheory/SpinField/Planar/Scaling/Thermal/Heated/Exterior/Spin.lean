module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Approximation

/-! One compact magnetic test on two grids. Both readings use the actual
field normalization and are compared to the central spin at the same
physical prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter NonGaussian Stress.Fixed

def spin (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (n : ℕ) (hn : 0 < n) (c : Fin 2) : Observable :=
  fun σ => (probeUnit ν S p (reciprocal n hn)).val * (σ 0).val c

def Spins (ν : Bond.State) {S : LatticeFamily} (hS : IsRawField S) (p : RealTest)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) : Prop :=
  ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ c : Fin 2, ∃ F : Bond.Test,
    Approx ν hS p u hu a (fun i => spin ν S p (u i) (hu i) c) ε F ∧
    Approx ν hS p v hv a (fun i => spin ν S p (v i) (hv i) c) ε F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
