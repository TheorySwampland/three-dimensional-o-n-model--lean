module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Inventory

/-! The retained input and the two independent families of transmitted slots have pairwise disjoint physical costs. -/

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
open Circuit.Action (bundle used)

variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → Finset Site} {R : I → Finset (Finset Site)} {Q : J → Finset Site}
    (h : Ledger U (ticket X A Q))

local notation "A₀" => univ.biUnion A
local notation "R₀" => univ.biUnion R
local notation "Q₀" => univ.biUnion Q

include h

omit [Fintype I] [Fintype J] in
theorem regions (he : ∀ i, Tracks (A i) ∅ (R i)) {i j : I} (hi : i ≠ j) :
    Disjoint (part (A i) ∅ (R i)) (part (A j) ∅ (R j)) :=
  apart (he i) (he j) (far_apart h i j hi)

omit [Fintype I] [Fintype J] in
theorem letters {i j : J} (hi : i ≠ j) :
    Disjoint ((Q i).image Port.letter) ((Q j).image Port.letter) := by
  rw [← clean,← clean]
  exact apart (empty _) (empty _) (idle_apart h i j hi)

omit [Fintype J] in
theorem left (hd : Tracks X B D) (he : ∀ i, Tracks (A i) ∅ (R i)) :
    Disjoint (bundle D (vacant X B D)) (univ.biUnion fun i => part (A i) ∅ (R i)) := by
  rw [bundle_eq,merge he (far_apart h),disjoint_union_left]
  exact ⟨disjoint_singleton_left.mpr old,apart hd (together he) (near_far h)⟩

theorem right (hd : Tracks X B D) (he : ∀ i, Tracks (A i) ∅ (R i)) :
    Disjoint (bundle D (vacant X B D) ∪ (univ.biUnion fun i => part (A i) ∅ (R i)))
      (univ.biUnion fun j => (Q j).image Port.letter) := by
  have hy : Disjoint (X ∪ A₀) Q₀ := disjoint_union_left.mpr ⟨near_idle h,far_idle h⟩
  rw [bundle_eq,merge he (far_apart h),plain,← clean,union_assoc,
    combine hd (together he) (near_far h),disjoint_union_left]
  exact ⟨disjoint_singleton_left.mpr old,apart (across hd (together he)) (empty _) hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask
end
