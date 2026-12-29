module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Window

/-! The outer window reads exactly one amplitude of the source.
Doubling the outer radius acts on its detectable projection by the
single measured spectral factor. -/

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

theorem Source.value (hs : Source h (bottom (componentKernel Q) Δ) p x J t u)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ)
    (ho : Full (componentKernel Q) Δ) (hp : p ≤ bottom (componentKernel Q) Δ + 1/1000) :
    let K := componentKernel Q
    let e := bottom K Δ
    (window K Δ x = 0 → x = 0) ∧
    window K Δ (flow (magneticExtension K) Δ (1/2) x) = 2^(-e) * window K Δ x := by
  intro K e
  have ht' : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  obtain ⟨hx,hv⟩ := hs.endpoint hS hQ ht hl hu hc ho hp
  obtain ⟨a,ha⟩ := Correlation.heated hS hQ ht hl hu hc h
  obtain ⟨b,hb,he⟩ := window_value ha
  rw [he x hx,he _ (band_invariant h.conformal h.bounded ht' e _ hx),
    flow_symm h.conformal h.bounded ht',ha.eigen _ ht',real_inner_smul_right]
  refine ⟨fun hh => hv ((mul_eq_zero.mp hh).resolve_right hb.ne'),?_⟩
  rw [one_div,Real.inv_rpow zero_le_two,Real.rpow_neg zero_le_two,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
