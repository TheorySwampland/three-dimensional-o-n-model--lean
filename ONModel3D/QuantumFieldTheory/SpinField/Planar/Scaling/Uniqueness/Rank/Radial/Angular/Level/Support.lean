module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Detection

/-! Positive insertions on vacuum wedges follow by testing the invariant cone. -/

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

theorem Preserved.support (hc : Preserved p hu C) (hx : Dual C (wedge (vacuum K Δ) x))
    (hy : wedge (vacuum K Δ) y ∈ C) : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y := by
  intro s hs hs' W κ hκ ht t
  exact hx _ (hc.insert hs hs' W hκ ht t _ hy)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
