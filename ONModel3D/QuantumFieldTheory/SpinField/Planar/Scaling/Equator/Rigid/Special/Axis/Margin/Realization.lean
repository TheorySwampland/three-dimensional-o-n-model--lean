module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Translation

/-! The joint spectrum and reflection-space translations of an actual magnetic cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision NonGaussian MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law energy)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

theorem exists_magnetic_embedding (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ (σ : Measure EnergyPoint) (hσ : Law (spatial Q) σ)
      (M : MomentFamily 2) (K : Rotation.Kernel 2) (c : ℝ) (_ : 0 < c)
      (hr : Rotation.JointMirrors M) (_ : Rotation.ChartDensity M K)
      (J : Lp ℂ 2 σ →ₗᵢ[ℂ] (hr.axis 0).gram.Space),
      σ.map Prod.fst = axialSpectrum Q ∧
      (∀ n (l : Fin n → Fin 2) (X : Config 2 n), X ∈ Rotation.chart n →
        Magnetic.kernel Q n l X = c ^ n * K n l X) ∧
      (∀ z, J (Embedding.packet hσ z) = Embedding.spin (hr.axis 0) c z) ∧
      ∀ (t : ℝ) (ht : 0 ≤ t) (y : Plane) (X : Lp ℂ 2 σ),
        Rotation.orbit (hr.axis 0) t y (J X) = J (packetMultiplier (energy hσ.cone) ht y X) := by
  obtain ⟨σ, hσ⟩ := joint_energy hν hS hp hQ
  obtain ⟨M, K, c, hc, hr, hd, hK, J, hJ⟩ := Embedding.reflect hν hS hp hQ hσ
  refine ⟨σ, hσ, M, K, c, hc, hr, hd, J, energy_marginal hν hS hp hQ hσ, hK, hJ, ?_⟩
  exact fun _ ht y X => orbit_intertwines hσ (hr := hr) hd J hJ ht y X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
