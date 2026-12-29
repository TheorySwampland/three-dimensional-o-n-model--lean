module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Seeded

/-! An occupied lower level would provide a nonzero positive eigenvector
below the channel floor. This excludes every earlier centered band. -/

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

variable {e : ℝ}

open Thermal.Dose.Neutral (Acute Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge both skew)
variable {C : ProperCone ℝ (Copies K Δ)} {p : Profile K Δ} {hu : Δ ≤ 3/4}

theorem Preserved.minimum (hc : Preserved p hu C) (hs : Seeded C) (ha : Acute C)
    (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (he : 0 ≤ e) (hf : Channel.Floor K Δ e)
    (hb : FiniteDimensional ℝ (Band (magneticExtension K) Δ e)) : Bottom K Δ e := by
  refine ⟨he,fun b hb₀ hbe => ?_⟩
  by_contra hn
  have hfin : FiniteDimensional ℝ (Band (magneticExtension K) Δ b) :=
    Submodule.finiteDimensional_of_le (band_mono hbe.le)
  obtain ⟨d,hd,hd',hl⟩ := first p.geometry (centered K Δ) hb₀ hfin hn
  have h : Bottom K Δ d := ⟨hd.1,hl⟩
  obtain ⟨z,hz,hz',hc'⟩ := h.reach hc hs hv hd'
  obtain ⟨hm,hΩ⟩ := centered_iff.mp hz.1
  have hp := hs.positive hv hΩ (ha _ hc')
  exact (hd.2.trans_lt hbe).not_ge (hp.lower p.geometry hf (h.eigen p hz) hm hΩ hz')

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
