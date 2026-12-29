module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity

/-! Every regular realization of the supporting magnetic cluster law
contains an isometric copy of its intrinsic joint spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading

open MeasureTheory Critical Critical.Interaction Collision NonGaussian Margin
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped ContDiff

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)}

theorem cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hw : J.Represents W) (hr : J.IsRegular) (ha : J.adjoint 0 = 0)
    (hq : 0 < q) (hy : 0 < line Q 1)
    (hm : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    ∃ σ : Measure EnergyPoint, Law (spatial Q) σ ∧
      (∀ f : RealTest, HasCompactSupport ⇑f → MemLp (read (windowOf f)) 2 σ) ∧
      ∃ V : Lp ℂ 2 σ →ₗᵢ[ℂ] E, Realizes J V := by
  obtain ⟨σ,h⟩ := joint_energy hν hS hp hQ
  have hk := (Projection.intrinsic hM).1
  have hd (x y : Point 2) (hn : x ≠ y) := pair_difference hν hS hp hQ hn
  exact ⟨σ,h,fun f hf => read_mem hM.2.2.1 hk hd h (windowOf_smooth f) (windowOf_compact hf),
    realize hM.2.2.1 hk hd h hw hr ha (energy_marginal hν hS hp hQ h) hq
      (capped hν hS hp hQ hy hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading
