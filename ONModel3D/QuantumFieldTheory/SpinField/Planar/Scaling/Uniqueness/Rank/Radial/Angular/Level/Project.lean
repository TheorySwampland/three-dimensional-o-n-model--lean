module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Limit

/-! At a strictly positive first centered energy, positive multiples
of the doubled heat flow converge to the vacuum wedge projection.
This transports every dual functional on the compressed cone back to
the entire cone. -/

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
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Thermal.Infrared
open Stress.Fusion.Odd
open Stress.Insertion

namespace Level

variable {d e t : ℝ} {x y : Magnetic K Δ}

open Thermal.Dose.Neutral (Acute Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge both skew)
variable {C : ProperCone ℝ (Copies K Δ)} {p : Profile K Δ} {hu : Δ ≤ 3/4}

open Double (compressed line)

variable [(front K Δ d).HasOrthogonalProjection]

theorem Bottom.paired (h : Bottom K Δ d) (p : Profile K Δ)
    (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (hd : 0 < d)
    {v : Copies K Δ} (hw : v ∈ skew (neutral K Δ)) :
    let D := flow (magneticExtension K) Δ
    let L := line (vacuum K Δ)
    let P := (front K Δ d).starProjection
    Tendsto (fun s : ℝ => (s^d)⁻¹ • both (D s) (D s) v) (𝓝[>] 0)
      (𝓝 ((both L P + both P L) v)) := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hi.rpow_const (p := d) (Or.inr hd.le)
  rw [Real.zero_rpow hd.ne'] at ht
  have hs := Stress.Fusion.Odd.Layer.eventually_unit
  exact Double.projected (vacuum K Δ) (flow (magneticExtension K) Δ) (residual K Δ d)
    (front K Δ d).starProjection (fun s : ℝ => s^d) ht
    (hs.mono fun _ hu => Real.rpow_pos_of_pos hu.1 _)
    (hs.mono fun _ hu => h.residual_bound p hu) (h.residual_limit p)
    (hs.mono fun _ hu _ hx => expansion p hv hu hx) hw

theorem Bottom.dual (h : Bottom K Δ d) (hc : Preserved p hu C)
    (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (hd : 0 < d) {z : front K Δ d}
    (hz : Dual (compressed C (front K Δ d) (vacuum K Δ)) z) :
    Dual C (wedge (vacuum K Δ) z.val) := by
  intro v hvc
  obtain ⟨y,hy,he,ht⟩ := Double.project (front K Δ d) (vacuum K Δ) (hc.skew v hvc)
  refine Double.dual_compressed hz ⟨y,hy,?_,ht⟩
  rw [← he]
  refine C.isClosed.mem_of_tendsto (h.paired p hv hd (hc.skew v hvc)) ?_
  filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with s hs
  exact C.smul_mem (hc.heat s hs v hvc) (inv_nonneg.mpr (Real.rpow_nonneg hs.1.le d))

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
