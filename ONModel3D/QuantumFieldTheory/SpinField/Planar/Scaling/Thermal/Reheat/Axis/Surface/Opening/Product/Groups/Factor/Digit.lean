module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Digit

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information

/-! An upper head label factors approximately into two labels acting on actual finite
digit patterns. The original spin law controls the mean square error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set UniqueCFT.Entropy
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (Bit block)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table)
open Equator.Contact.Outer.Entry (Head head observe)
open Recovery.Plane.Footprint (J J_le)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Equator.Contact.Outer.Redraw (flag)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

/-- Factor a strongly recovered upper head label through two half-window digit patterns.
The resulting finite labels themselves have strong magnetic limits. -/
theorem factor_flags {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (hi : Expands r)
    {A C B D : Sites} {k : ℕ → ℕ} (hBD : ∀ n, B n ⊆ D n)
    {D' C' S' : Set ℂ} (hoC : IsOpen C') (hoS : IsOpen S') (hcover : D' ⊆ C' ∪ S')
    (hD : Transports ρ β μ π g (fun n => table (block (k n) (D n))) (J μ D'))
    (hC : Transports ρ β μ π g (fun n => table (block (k n) (C n))) (J μ C'))
    (hRing : Transports ρ β μ π g (fun n => table (block (k n) (D n \ A n))) (J μ S'))
    {I : Type} [Fintype I] [DecidableEq I]
    {L : Field 2 → I} {P : ∀ n, Head (B n) (D n) (k n) → I}
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hP : Strong (A := B) (P := D) (k := k) ρ π g L P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K H : ℕ) (l : ∀ n, Pattern (block (k n) (C n)) → Fin K)
      (w : ∀ n, Pattern (block (k n) (D n \ A n)) → Fin H)
      (c : I → Fin K → Fin H → ℝ) (L₁ : Field 2 → Fin K) (L₂ : Field 2 → Fin H),
      Measurable L₁ ∧ Measurable L₂ ∧ (∀ i u v, 0 ≤ c i u v ∧ c i u v ≤ 1) ∧
      (∀ i, Square ρ (fun n x => flag i (l n (observe (block (k n) (C n)) (π n x))))
        (fun x => flag i (L₁ (g x)))) ∧
      (∀ i, Square ρ (fun n x => flag i (w n (observe (block (k n) (D n \ A n)) (π n x))))
        (fun x => flag i (L₂ (g x)))) ∧
      ∀ᶠ n in atTop, ∀ i, (∫ σ, (flag i (P n (head (B n) (D n) (k n) σ)) -
        c i (l n (observe (block (k n) (C n)) σ))
          (w n (observe (block (k n) (D n \ A n)) σ)))^2 ∂(XY.freeState (β n)).toMeasure) ≤ ε := by
  have hHm (n : ℕ) : Measurable[table (block (k n) (D n))] (head (B n) (D n) (k n)) := by
    have hm := comap_measurable (m := inferInstance) (head (B n) (D n) (k n))
    rwa [Equator.Contact.Outer.Entry.head_comap (hBD n) (k n)] at hm
  have hPm (n : ℕ) (i : I) :
      MeasurableSet[table (block (k n) (D n))] ((P n ∘ head (B n) (D n) (k n)) ⁻¹' {i}) :=
    hHm n (Set.toFinite ((P n) ⁻¹' {i})).measurableSet
  obtain ⟨L₁,L₂,c,A₁,A₂,hA₁,hA₂,hS₁,hS₂,hc,herr⟩ :=
    factor_flags_of_cover r hS hR hi hoC hoS hcover hD hC hRing hL
      hPm hP hε
  choose l hl using fun n => factor_readout (L₁.read 0) (hA₁ n)
  choose w hw using fun n => factor_readout (L₂.read 0) (hA₂ n)
  have hL₁ : Measurable L₁.read :=
    measurable_to_countable' fun i => J_le μ C' _ (L₁.measurable_fiber i)
  have hL₂ : Measurable L₂.read :=
    measurable_to_countable' fun i => J_le μ S' _ (L₂.measurable_fiber i)
  refine ⟨L₁.size,L₂.size,l,w,fun i u v => c i (u,v),L₁.read,L₂.read,hL₁,hL₂,
    fun i u v => hc i (u,v),fun i => ?_,fun i => ?_,?_⟩
  · simpa only [← hl] using hS₁ i
  · simpa only [← hw] using hS₂ i
  filter_upwards [herr] with n hn
  intro i
  let e (σ : Config) :=
    (flag i (P n (head (B n) (D n) (k n) σ)) - c i (A₁ n σ,A₂ n σ))^2
  have hA₁m : Measurable (A₁ n) :=
    measurable_to_countable' fun j => hC.le n _ (hA₁ n j)
  have hA₂m : Measurable (A₂ n) :=
    measurable_to_countable' fun j => hRing.le n _ (hA₂ n j)
  have hm : Measurable (fun σ => flag i (P n (head (B n) (D n) (k n) σ))) :=
    Measurable.ite (hD.le n _ (hPm n i)) measurable_const measurable_const
  have hem : Measurable e := (hm.sub
    ((measurable_of_countable (c i)).comp (hA₁m.prodMk hA₂m))).pow_const _
  have hmap := integral_map_of_stronglyMeasurable (μ := ρ) (r.mesh n).measurable hem.stronglyMeasurable
  rw [(r.mesh n).map_eq] at hmap
  simp only [← hl,← hw]
  exact hmap.trans_le (hn i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end
