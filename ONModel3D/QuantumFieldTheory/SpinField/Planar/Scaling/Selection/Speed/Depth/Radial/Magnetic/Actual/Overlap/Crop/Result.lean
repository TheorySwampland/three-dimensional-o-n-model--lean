module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Deduct

/-! Crop a tight trial onto a smaller common panel without changing its field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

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

set_option maxHeartbeats 2400000 in
theorem Trial.crop [Nonempty A]
    (h : Trial hc β hκ l y hq hh S H F T j)
    (hT : Trial.Tight hc hκ l y hq S H F T j)
    (hy : PositiveScale l y) (hp : Physical ν η)
    (ht : ∀ B > (0:ℝ), ∀ᶠ i in slice l y B, Step ν hc (q i) (q (after i)) η)
    (hs : ∀ i, S' i ≤ S i) (hg : Wide l y S')
    (hj : 0 < j) :
    Trial hc β hκ l y hq hh S' H (Overlap.crop hs F)
      (fun i => ((T i).1,rowError hc hκ hq H (Overlap.crop hs F) i (S := S'))) j := by
  refine ⟨?_,?_,h.converges,h.symmetric,h.field,fun _ _ => .of_forall fun _ => rfl⟩
  · obtain ⟨k,hk,hf⟩ := h.small
    exact ⟨k,hk,fun B hB => Overlap.small (F := F) hs (hf B hB)⟩
  obtain ⟨k,hk,hv⟩ := hT
  obtain ⟨k',_,he⟩ := (err_flat (S := S) (F := F) hκ hq j h.small hy hp ht hs hg).neg
  refine ⟨max k k',hk.trans (le_max_left ..),fun B hB => ?_⟩
  obtain ⟨b,he⟩ := he B hB j
  apply deduct (E := fun i => -err hc hκ hq hs H F j i) hy hs hj (hv B hB) he
  filter_upwards [ht B hB,h.row B hB] with i hu hr
  exact match_row hc hκ hq H F T hs j i hu.push hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
