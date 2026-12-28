module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Definition

/-! # The low-energy restriction of the lattice transfer representation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]


/-- Exact heat compression, and the error from removing the projection
on integer displacement vectors. The axes are in the order time, first
transverse axis, second transverse axis. -/
structure Cut (L : Layer ν t H) (j k : Fin 3) {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {C R : ℝ} (D : Cone.Modes K C R) (π : Cone.Rep K H) : Prop where
  vac : π 1 L.vac = L.vac
  heat_vac : ∀ s : ℕ, D.heat π s L.vac = L.vac
  heat_left : ∀ s : ℕ, π 1 * L.T ^ s = D.heat π s
  heat_right : ∀ s : ℕ, L.T ^ s * π 1 = D.heat π s
  error : ∀ v : Site, 0 ≤ v t →
    ‖L.step v - D.transfer π 0 ((v t : ℂ) / R) ((v j : ℂ) / R) ((v k : ℂ) / R)‖ ≤
      Real.exp (-(v t : ℝ) * R ^ (-(1/4 : ℝ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
