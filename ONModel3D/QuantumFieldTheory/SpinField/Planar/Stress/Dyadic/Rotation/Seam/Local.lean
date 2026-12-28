module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Sample

/-! # Local analytic input for rotation charts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open QFTInfra.Foundation
open Real (exp)
open Shear (Gap Good Regular gamma rotate)
open Harmonic (coord)
open Seam (targets samples)

/-- A local choice of time direction, its holomorphic angle chart and
the comparison with the lattice at each real argument. -/
def LocalCharts (ν : Grid.Law) (V : Signal) (R N C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N →
    ∀ (t j : Fin 3) (h : t ≠ j) (l : Fin (2*d) → Fin 2)
      (x : Config 2 (2*d)) (η : ℝ),
    cutoff R ≤ η → η ≤ 1 → Gap t j η x →
    ∀ (θ : ℝ) (σ : Bool),
      Regular (if σ then j else t) (if σ then t else j) (gamma N / 2) (rotate h θ x) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ∀ s : ℝ, |s-θ| ≤ 2*(N^121)⁻¹ →
          Seam.Fits N R (targets h x s) (samples ν R (weight d η) l) (F s) ∧
          ‖F s - ((weight d η * pointMoment ν R l (rotate h s x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) ∧
          ∀ b : ℝ, |b| ≤ 4*N^16 →
            ‖F (coord s b)‖ ≤ exp (C*N^17) ∧
            F (coord s b) = weighted V d (if σ then j else t) (if σ then t else j) l
              (rotate h s x) (if σ then -b else b) η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
