module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Support

/-! The first occupied centered level contains a nonzero cone reading. -/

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

variable {d : ℝ}

open Thermal.Dose.Neutral (Acute Dual)
open Thermal.Dose.Neutral.Fourier (Label Cut)
open Double (wedge both skew)
variable {C : ProperCone ℝ (Copies K Δ)} {p : Profile K Δ} {hu : Δ ≤ 3/4}

theorem Bottom.reach (h : Bottom K Δ d) (hc : Preserved p hu C) (hs : Seeded C)
    (hv : ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1) (hn : front K Δ d ≠ ⊥) :
    ∃ z ∈ front K Δ d, z ≠ 0 ∧ wedge (vacuum K Δ) z ∈ C := by
  obtain ⟨a,ha,hx,hz⟩ := witness p hv hn
  refine ⟨_,centered_cut p d hx,hz,?_⟩
  refine C.isClosed.mem_of_tendsto (h.single p hx) ?_
  filter_upwards [Layer.eventually_unit] with s hs'
  refine C.smul_mem (hc.heat s hs' _ ?_) (inv_nonneg.mpr (Real.rpow_nonneg hs'.1.le d))
  rw [center_wedge]
  exact hs.word a ha

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
