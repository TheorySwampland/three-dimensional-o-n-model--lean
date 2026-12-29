module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Footprint

/-! A covered magnetic region can replace its finite lattice labels by a bounded
table on two labels, each read from one side of the cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set
open Plane.Bridge (Config)
open NonGaussian (betaChi)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Footprint (J)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Redraw (Label flag)
open scoped Topology

/-- Finite upper labels that strongly transport to a covered magnetic region
are approximated by a common pair of true side labels. -/
theorem factor_flags_of_cover {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] [DecidableEq I]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure Config} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hi : Expands r)
    {D U V : Set ℂ} (hoU : IsOpen U) (hoV : IsOpen V) (hcover : D ⊆ U ∪ V)
    {DD DU DV : ℕ → MeasurableSpace Config}
    (hD : Transports ρ ν.toMeasure μ π g DD (J μ D))
    (hU : Transports ρ ν.toMeasure μ π g DU (J μ U))
    (hV : Transports ρ ν.toMeasure μ π g DV (J μ V))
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
    (Entry.represented_of_realization hS hl r (J μ U))
    (Entry.represented_of_realization hS hl r (J μ V))
    (footprint_le_join_of_cover r hν hS ha hl hμ hi hoU hoV hcover) hu hPm' hP
    (fun i n σ => hb i (P n σ)) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
