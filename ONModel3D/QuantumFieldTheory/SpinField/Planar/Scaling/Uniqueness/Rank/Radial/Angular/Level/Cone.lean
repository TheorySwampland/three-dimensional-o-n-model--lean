module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.First

/-! The operations used on the full two-copy cone. The initial
test for a cut has a common constant term and independently smoothed
first and second coefficients. Only the first coefficient must
converge when the dipole windows shrink. -/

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

structure Preserved (p : Profile K Δ) (hu : Δ ≤ 3/4) (C : ProperCone ℝ (Copies K Δ)) :
    Prop where
  skew : ∀ v ∈ C, v ∈ Double.skew (neutral K Δ)
  heat : ∀ s, UnitRadius s → ∀ v ∈ C,
    both (flow (magneticExtension K) Δ s) (flow (magneticExtension K) Δ s) v ∈ C
  turn : ∀ i : Fin 3, ∀ v ∈ C,
    both (Thermal.Dose.Leg.flip K Δ i) (Thermal.Dose.Leg.flip K Δ i) v ∈ C
  insert : ∀ {s : ℝ}, 0 < s → s < 1/4 →
    ∀ (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ),
      tsupport κ ⊆ interior W.site → ∀ t, ∀ v ∈ C, p.insertion hu W hκ t v ∈ C

structure Seeded (C : ProperCone ℝ (Copies K Δ)) : Prop where
  word : ∀ a : Sheet, Thermal.Dose.Neutral.Fourier.charge a.q = 0 →
    wedge (vacuum K Δ) (a.value K Δ) ∈ C
  cut : ∀ n (b : Label (n+1)) (c : Cut b),
    ∃ A B : ℕ → Copies K Δ,
      Tendsto A atTop (𝓝 (wedge (c.pair.read K Δ) (c.mixed K Δ))) ∧
      ∀ j t, wedge (vacuum K Δ) (c.rest.read K Δ) + (2*t : ℝ) • A j + (t : ℝ)^2 • B j ∈ C

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
