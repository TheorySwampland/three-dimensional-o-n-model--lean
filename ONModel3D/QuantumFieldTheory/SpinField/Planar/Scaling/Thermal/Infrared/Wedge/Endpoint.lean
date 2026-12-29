module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Ground

/-! Application of the mixed angular test on a heated magnetic
endpoint. The wall count, the singlet floor and the nonzero dipole
state all come from the very same field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

open Channel (bottom ground)
open Reheat (componentKernel)
open Stress.Fusion.Odd (Full)

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ p J : ℝ}
    {x : Dose.Leg.Magnetic (componentKernel Q) Δ} {t : ℕ → ℝ}
    {u : ℕ → Dose.Leg.Magnetic (componentKernel Q) Δ}
    {h : Dose.Leg.Geometry (componentKernel Q) Δ}

theorem Source.endpoint (hs : Source h (bottom (componentKernel Q) Δ) p x J t u)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ)
    (ho : Full (componentKernel Q) Δ) (hp : p ≤ bottom (componentKernel Q) Δ + 1/1000) :
    let e := bottom (componentKernel Q) Δ
    x ∈ Stress.Insertion.Radial.Band (magneticExtension (componentKernel Q)) Δ e ∧
      (⟪x,ground h e⟫_ℝ = 0 → x = 0) := by
  intro e
  have he := Channel.bounds hS hQ ht hl hu hc
  have hh := he.2.trans_le (min_le_right _ _)
  exact hs.exposed (Kernel.realization hS hQ ht hl hu hc) ho
    (Infrared.Pair.heated hS hQ ht hl.le hc) (Channel.automatic hS hQ ht hl.le hc).sup
    (Wall.finite hS hQ ht hl.le hc _) ((by linarith only [hl] : 1 ≤ 2*Δ).trans he.1)
    (by linarith only [hp]) (by linarith only [hp,hh]) (Ground.neutral h _)
    (Ground.pos h (Channel.nonzero hS hQ ht hl hu hc h)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
