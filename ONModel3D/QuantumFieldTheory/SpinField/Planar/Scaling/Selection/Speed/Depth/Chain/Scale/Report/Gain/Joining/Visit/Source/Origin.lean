module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Characteristic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Source.Physical

/-! Read compact vector powers on the normalized law without imposing an absolute bound at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology Classical

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

open Critical (projectTest projectTest_apply sum_component_project hasCompactSupport_projectTest)
open NonGaussian
open Equator.Rigid (normalizedKernel normalizedLaw)

theorem compact_power (hp : Collision.HasProducts μ) (h : RepresentsCompactMoments μ K)
    {f : SpinTest 2} (hf : HasCompactSupport ⇑f) (n : ℕ) :
    (∫ ω, (ω f)^n ∂μ.toMeasure) = diagonal K f n := by
  let v (c : Fin n → Fin 2) (i : Fin n) :=
    componentTest (N := 2) (c i) (projectTest (N := 2) (c i) f)
  have he (ω : Field 2) : (ω f)^n =
      ∑ c : Fin n → Fin 2, ∏ i, ω (v c i) := by
    unfold v
    rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin 2) =>
      ω (componentTest (N := 2) j (projectTest (N := 2) j f)))]
    simp only [← map_sum,Fin.prod_const]
    exact congrArg (fun v => (ω v)^n) (sum_component_project f).symm
  simp only [he]
  refine (integral_finsetSum Finset.univ (fun c _ => hp n (v c))).trans ?_
  exact Finset.sum_congr rfl fun c _ =>
    (h n c (fun i => projectTest (N := 2) (c i) f)
      (fun i => hasCompactSupport_projectTest hf _)).2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {G : Reference.Source}

theorem center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hg : Reference.Generates G μ) (hk : RepresentsCompactMoments μ (normalizedKernel Q)) :
    μ = normalizedLaw Q := by
  obtain ⟨F,hF⟩ := Packet.generates hν hS hp hQ
  refine compact_unique hg.interior_zero hF.interior_zero fun f hf n => ?_
  exact (compact_power (products hg) hk hf n).trans
    (compact_power (products hF) hm hf n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
