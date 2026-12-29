module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed

/-! A single vacuum leg survives the centered heat limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d : ℝ}

theorem center_wedge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Ω x : H) :
    Double.wedge Ω (x - ⟪x,Ω⟫_ℝ • Ω) = Double.wedge Ω x := by
  rw [← Double.bundle_apply,map_sub,map_smul,Double.bundle_apply,Double.bundle_apply,
    show Double.wedge Ω Ω = 0 by rw [Double.wedge,sub_self,smul_zero],smul_zero,sub_zero]

theorem Bottom.single (h : Bottom K Δ d) (p : Profile K Δ) {x : Magnetic K Δ}
    (hx : x ∈ centered K Δ) :
    Tendsto (fun s : ℝ => (s^d)⁻¹ • Double.both (flow (magneticExtension K) Δ s)
      (flow (magneticExtension K) Δ s) (Double.wedge (vacuum K Δ) x)) (𝓝[>] 0)
      (𝓝 (Double.wedge (vacuum K Δ)
        (Energy.cut p.geometry.conformal p.geometry.bounded d x))) := by
  refine (Double.wedge_limit (tendsto_const_nhds (x := vacuum K Δ))
    (h.limit p hx)).congr' ?_
  filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with s hs
  rw [Double.both_wedge,flow_vacuum p.geometry hs,← Double.bundle_apply,map_smul]
  rfl

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
