module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Factor.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Factor.Footprint

/-! A covered magnetic region can replace its finite lattice labels by a bounded
table on two labels, each read from one side of the cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Footprint (J)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Equator.Contact.Outer.Redraw (Label flag)
open scoped Topology

/-- Finite upper labels that strongly transport to a covered magnetic region
are approximated by a common pair of true side labels. -/
theorem factor_flags_of_cover {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] [DecidableEq I]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (hi : Expands r)
    {D U V : Set ℂ} (hoU : IsOpen U) (hoV : IsOpen V) (hcover : D ⊆ U ∪ V)
    {DD DU DV : ℕ → MeasurableSpace Config}
    (hD : Transports ρ β μ π g DD (J μ D))
    (hU : Transports ρ β μ π g DU (J μ U))
    (hV : Transports ρ β μ π g DV (J μ V))
    {L : Field 2 → I} {P : ℕ → Config → I}
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hPm : ∀ n i, MeasurableSet[DD n] (P n ⁻¹' {i}))
    (hP : ∀ i, Square ρ (fun n x => flag i (P n (π n x))) (fun x => flag i (L (g x))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L₁ : Label (J μ U)) (L₂ : Label (J μ V)) (c : I → Fin L₁.size × Fin L₂.size → ℝ)
      (A : ℕ → Config → Fin L₁.size) (B : ℕ → Config → Fin L₂.size),
      (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      (∀ n i, MeasurableSet[DV n] (B n ⁻¹' {i})) ∧
      (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L₁.read (g x)))) ∧
      (∀ i, Square ρ (fun n x => flag i (B n (π n x))) (fun x => flag i (L₂.read (g x)))) ∧
      (∀ i y, 0 ≤ c i y ∧ c i y ≤ 1) ∧
      ∀ᶠ n in atTop, ∀ i,
        (∫ x, (flag i (P n (π n x)) - c i (A n (π n x),B n (π n x)))^2 ∂ρ) ≤ ε := by
  have hm (i : I) : Measurable (fun φ => flag i (L φ)) :=
    Measurable.ite (hL i) measurable_const measurable_const
  have hb (i w : I) : 0 ≤ flag i w ∧ flag i w ≤ 1 := by unfold flag; split_ifs <;> norm_num
  have hu (i : I) : MemLp (fun φ => flag i (L φ)) 2 μ.toMeasure :=
    mem_unit (hm i) fun φ => hb i (L φ)
  have hPm' (i : I) (n : ℕ) : Measurable[DD n] (fun σ => flag i (P n σ)) :=
    Measurable.ite (hPm n i) measurable_const measurable_const
  exact factor_projected r.mesh r.field hD hU hV
    (Surface.Plane.Arm.Collar.Entry.represented_of_realization r hS hR (J μ U))
    (Surface.Plane.Arm.Collar.Entry.represented_of_realization r hS hR (J μ V))
    (footprint_le_join_of_cover r hS hR hi hoU hoV hcover) hu hPm' hP
    (fun i n σ => hb i (P n σ)) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
