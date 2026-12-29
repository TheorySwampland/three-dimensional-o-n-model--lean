module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Local

/-! Valid drawings meet the geometric and regularity conditions of the physical two-hole charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

open Planar.Recovery.Plane.Arm.Product.Physical (Holes)
open Planar.Recovery.Plane.Arm.Product.Reset (Ringed)
open Planar.Recovery.Plane.Contact (sampledInformation)

private theorem ring_union {ι : Type} {g : ι → Halo} {t : ℝ} (hv : Halo.Valid g μ t) (I : Set ι) :
    group (fun i => (g i).hole t) I ∪
      (group (fun i => (g i).outer t) I \ group (fun i => (g i).hole t) I) =
        group (fun i => (g i).outer t) I :=
  union_sdiff_cancel (group_mono (fun i => subset_closure.trans (hv.contained i)) I)

private theorem ringed {ι : Type} [Finite ι] {g : ι → Halo} {t : ℝ} (hv : Halo.Valid g μ t) (I : Set ι) :
    Ringed (group (fun i => (g i).hole t) I) (group (fun i => (g i).hole t) Iᶜ)
      (group (fun i => (g i).outer t) I \ group (fun i => (g i).hole t) I) where
  open_hole := group_open (fun i => (g i).hole_open t) I
  bounded_hole := group_bounded (fun i => (Halo.hole_window (g i) t).bounded) I
  bounded_ring := (group_bounded (fun i => (Halo.outer_window (g i) t).bounded) I).subset sdiff_subset
  hole_ring := disjoint_sdiff_right
  apart := by
    rw [closure_group,closure_group]
    exact group_apart (fun i k hik => hv.disjoint hik) I
  ring_apart := by
    refine Disjoint.mono sdiff_subset (group_mono (fun i => subset_closure.trans (hv.contained i)) Iᶜ) ?_
    exact group_apart (fun i k hik => (hv.apart hik).mono subset_closure subset_closure) I
  collar := by
    rw [ring_union hv I,(group_open (fun i => (g i).outer_open t) I).isClosed_compl.closure_eq,closure_group]
    exact disjoint_compl_right_iff_subset.mpr (group_mono (fun i => hv.contained i) I)

include r hν hS ha hl hn hW ht he in
/-- A splitting of a valid drawing satisfies all conditions of the physical two-hole theorem. -/
theorem holes_physical {ι : Type} [Finite ι] {g : ι → Halo} {t₀ : ℝ} (hv : Halo.Valid g μ t₀)
    {I : Set ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty) {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y)
    (bX : Bornology.IsBounded X) (bY : Bornology.IsBounded Y)
    (hXc : closure (group (fun i => (g i).outer t₀) I) ⊆ X)
    (hYc : closure (group (fun i => (g i).outer t₀) Iᶜ) ⊆ Y) (hd : Disjoint (closure X) (closure Y)) :
    Holes ρ ν μ π G a (group (fun i => (g i).hole t₀) I) (group (fun i => (g i).hole t₀) Iᶜ)
      (group (fun i => (g i).outer t₀) I \ group (fun i => (g i).hole t₀) I)
      (group (fun i => (g i).outer t₀) Iᶜ \ group (fun i => (g i).hole t₀) Iᶜ) X Y := by
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  have hregular (K : Set ι) := Halo.exterior r hν hS ha hl hn hi hv.smooth K
  have hring (K : Set ι) : Planar.Recovery.Plane.Arm.Regular ρ ν μ π G a
      (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K)ᶜ := by
    have hc := Halo.collar r hν hS ha hl hn hi hv.smooth K K
    have hset : (closure (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K)ᶜ)ᶜ =
        group (fun i => (g i).outer t₀) K \ closure (group (fun i => (g i).hole t₀) K) := by
      rw [closure_compl,compl_compl,Set.sdiff_eq,interior_inter,
        (group_open (fun i => (g i).outer_open t₀) K).interior_eq,interior_compl]
      rfl
    unfold Planar.Recovery.Plane.Arm.Regular
    rw [hset]
    simp only [compl_compl]
    exact hc
  have hp := ringed hv I
  have hq := ringed hv Iᶜ
  rw [compl_compl] at hq
  have hne (K : Set ι) (hK : K.Nonempty) : (group (fun i => (g i).hole t₀) K).Nonempty := by
    obtain ⟨i,hi'⟩ := hK
    exact (hv.inhabited i).mono (group_subset (h := fun i => (g i).hole t₀) hi')
  have hmeas (K : Set ι) : MeasurableSet
      (group (fun i => (g i).outer t₀) K \ group (fun i => (g i).hole t₀) K) :=
    (group_open (fun i => (g i).outer_open t₀) K).measurableSet.diff
      (group_open (fun i => (g i).hole_open t₀) K).measurableSet
  refine ⟨hp,hq,hne I hI,hne Iᶜ hIc,hmeas I,hmeas Iᶜ,hregular I,hregular Iᶜ,?_,hring I,hring Iᶜ,
    hX,hY,bX,bY,?_,?_,hd⟩
  · have hu : group (fun i => (g i).hole t₀) I ∪ group (fun i => (g i).hole t₀) Iᶜ = Halo.holes g univ t₀ := by
      rw [group_union]
      simp [Halo.holes]
    rw [hu]
    exact hregular univ
  · rwa [ring_union hv I]
  · rwa [ring_union hv Iᶜ]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
