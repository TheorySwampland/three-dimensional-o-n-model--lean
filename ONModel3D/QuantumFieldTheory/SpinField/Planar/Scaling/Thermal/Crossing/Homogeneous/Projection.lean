module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection.Kernel

/-! The conformal kernel supplies the exponent before imposing
any spin bound. Projection data are used after deriving scaling of
the entire law. The same damped spectral measures enter crossing. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter NonGaussian QFTInfra.CFT
open Crossing (Spectrum Resolution Homogeneous)
open Crossing.Unitarity (Bands Projection Relations)

structure Projected (Q : FieldLaw 2) (Δ : ℝ) (μ : Spectrum) where
  unit : Spacing
  M : MomentFamily 2
  K : Kernel 2
  moments : RepresentsMoments (Q.map (fun ω => unit.val • ω)) M
  separated : RepresentsSeparated M K
  conformal : Conformal K Δ
  axis : K 2 ![0,0] ![0, Pi.single 0 1] = 1
  lower : 1/2 < Δ
  upper : Δ ≤ 3/4
  radial : Scales Q Δ → Resolution (K 4) Δ μ
  space : Scales Q Δ → ∃ (V H : Type)
    (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (A : ConformalAction 2 V) (W : Bands A) (P : Projection W H Q Δ),
    Relations A ∧ P.Dipoles μ

namespace Projected

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {μ : Spectrum} (d : Projected Q Δ μ)

include d in
theorem homogeneous : Homogeneous Q Δ :=
  Homogeneous.of_conformal d.moments d.separated d.conformal

include d in
theorem spin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q Δ) :
    Spectrum.SpinBound μ := by
  obtain ⟨V,H,hV,hV',hH,hH',A,W,P,ha,hd⟩ := d.space hs
  exact P.cluster_spin hν hS hf hQ hs d.lower ha hd

def toRadial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q Δ) :
    Radial Q Δ μ :=
  ⟨d.unit,d.M,d.K,d.moments,d.separated,d.conformal,d.axis,d.radial hs,
    d.spin hν hS hf hQ hs,d.lower,d.upper⟩

end Projected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
