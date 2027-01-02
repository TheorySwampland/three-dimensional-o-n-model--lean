module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Combine

/-! Read the supports and the complement of unused sites from the same finite roster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask

open Finset Acceleration
open Register (Packet)
open Circuit.Action (Port)
open Board (vacant)
open scoped Classical
variable {H : ℝ} {B X Y V W U : Finset Site} {D E : Finset (Finset Site)}
    {x : Site} {p : Port}

set_option maxHeartbeats 800000
open Roster (ticket rest Ledger)

variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → Finset Site} {R : I → Finset (Finset Site)} {Q : J → Finset Site}
    (h : Ledger U (ticket X A Q))

local notation "A₀" => univ.biUnion A
local notation "R₀" => univ.biUnion R
local notation "Q₀" => univ.biUnion Q

include h

omit [Fintype J] in
theorem near_far : Disjoint X A₀ := by
  refine disjoint_left.mpr fun x hx ha => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  exact disjoint_left.mp (h.separated none (some (.inl i)) (by simp)) hx hi

omit [Fintype I] in
theorem near_idle : Disjoint X Q₀ := by
  refine disjoint_left.mpr fun x hx ha => ?_
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
  exact disjoint_left.mp (h.separated none (some (.inr j)) (by simp)) hx hj

theorem far_idle : Disjoint A₀ Q₀ := by
  refine disjoint_left.mpr fun x ha hb => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
  exact disjoint_left.mp (h.separated (some (.inl i)) (some (.inr j)) (by simp)) hi hj

omit [Fintype I] [Fintype J] in
theorem far_apart (i j : I) (hn : i ≠ j) : Disjoint (A i) (A j) :=
  h.separated (some (.inl i)) (some (.inl j)) (by simpa using hn)

omit [Fintype I] [Fintype J] in
theorem idle_apart (i j : J) (hn : i ≠ j) : Disjoint (Q i) (Q j) :=
  h.separated (some (.inr i)) (some (.inr j)) (by simpa using hn)

theorem cover :
    U \ rest U (ticket X A Q) = (X ∪ A₀) ∪ Q₀ := by
  have hs : univ.biUnion (ticket X A Q) ⊆ U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact h.inside i hi
  rw [rest,Finset.sdiff_sdiff_eq_self hs]
  ext x
  simp only [mem_biUnion,mem_union,mem_univ,true_and]
  constructor
  · rintro ⟨_|(i|j),hx⟩
    · exact .inl (.inl hx)
    · exact .inl (.inr ⟨i,hx⟩)
    exact .inr ⟨j,hx⟩
  rintro ((hx|⟨i,hx⟩)|⟨j,hx⟩)
  · exact ⟨none,hx⟩
  · exact ⟨some (.inl i),hx⟩
  exact ⟨some (.inr j),hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask
end
