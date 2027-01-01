module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Result

/-! Advance a tight trial by one time index on each logarithmic slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}
open MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update (Layers)
open Actual.Update.Power (Pair update)
open Actual.Update.Ring (Physical Step input span)
open Actual.Update.Dual (reading)
open Meet.Reading (positive)
open Chain.Scale.Report.Gain.Carrier (Decays)

local notation "Ω" => SpinConfiguration 2
variable {m S₀ n : ℕ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure Ω} {η : ℝ} {hc : Meet.Mixing.Interior K} {κ : ℝ}
    {hq : ∀ i, Lower (q i) κ} {hκ : 0 < κ} {H : Time → Layers A} {S' : ℕ → ℕ}
open Actual.Stream (pair rowError terms orders)
open Finset
open Recovery.Letter.Restart.Symmetry (Group3)

variable {β : Group3 →* Equiv.Perm A} {hh : ∀ i, Homogeneous (q i)}
    {j : ℕ} {T : ∀ i : Time, Pair A (S i.1)}

theorem shift_price {p : Time → Letters A} {k : ℕ} {B : ℝ} (hy : PositiveScale l y)
    (h : Budget (I := Time) (A := A) (slice l y (B+1)) (fun i => y i.1)
      p q (S := fun i => S i.1) T j k) :
    Budget (I := Time) (A := A) (slice l y B) (fun i => y i.1)
      (p ∘ after) (q ∘ after) (S := fun i => S i.1) (fun i => T (after i)) j k := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  exact ⟨d,hd,(next_slice hy B).eventually h⟩

set_option maxHeartbeats 2400000 in
theorem shift [Nonempty A] (hy : PositiveScale l y) (h : Trial hc β hκ l y hq hh S H F T j)
    (hu : Trial.Tight hc hκ l y hq S H F T j) :
    Trial hc β hκ l y (q := q ∘ after) (fun i => hq (after i)) (fun i => hh (after i))
      S (H ∘ after) (fun i => F (after i)) (fun i => T (after i)) j ∧
    Trial.Tight hc hκ l y (q := q ∘ after) (fun i => hq (after i))
      S (H ∘ after) (fun i => F (after i)) (fun i => T (after i)) j := by
  have ht : Trial.Tight hc hκ l y (q := q ∘ after) (fun i => hq (after i))
      S (H ∘ after) (fun i => F (after i)) (fun i => T (after i)) j := by
    obtain ⟨k,hk,hu⟩ := hu
    exact ⟨k,hk,fun B hB => shift_price (S := S) hy (hu (B+1) (by positivity))⟩
  refine ⟨⟨?_,ht.lower hy,?_,?_,?_,?_⟩,ht⟩
  · obtain ⟨k,hk,hu⟩ := h.small
    exact ⟨k,hk,fun B hB => shift_price (S := S) hy (hu (B+1) (by positivity))⟩
  · exact fun B hB => (next_slice hy B).eventually (h.converges (B+1) (by positivity))
  · exact fun B hB => (next_slice hy B).eventually (h.symmetric (B+1) (by positivity))
  · intro k hk B hB
    obtain ⟨d,hd,hr⟩ := h.field k hk (B+1) (by positivity)
    exact ⟨d,hd,(next_slice hy B).eventually hr⟩
  · exact fun B hB => (next_slice hy B).eventually (h.row (B+1) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end
