module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Silent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For two tag widths, use the chosen pole of the larger one. The
physical scalar then agrees for the entire unchanged exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Spherical.Projection
open Spherical.Projection.Registration
open Network.Flow.Mark (moment word)
open Letter.Period.Magnetic.Short (locations)
open Letter.Period.Magnetic.Short.Free (join_location)

variable {O : Graph} {r' : ℝ} {i : Fin 2} {y : Point 2}

omit [Fintype κ] in
theorem clears {z : Atlas.Space}
    (hh : (tick M r).val ≤ (tick M r').val)
    (h : (Patch.union (one M r' i y) O).Clearance (M.guard/2) F.ratio.val z) :
    (Patch.union (one M r i y) O).Clearance (M.guard/2) F.ratio.val z := by
  have aux (j : Bool) (k : Fin (Patch.pair (one M r' i y) O j).word.1) :
      M.guard/2 * (Patch.pair (one M r' i y) O j).finalScale F.ratio.val k ≤
        dist ((Patch.pair (one M r' i y) O j).point k) (-z) := by
    have ht := h (Registration.position (Patch.pair (one M r' i y) O) ⟨j,k⟩)
    simpa only [Patch.union,pool_final,pool_point] using ht
  intro k
  obtain ⟨⟨j,k⟩,rfl⟩ := (Registration.position (Patch.pair (one M r i y) O)).surjective k
  simp only [Patch.union,pool_final,pool_point]
  cases j
  · have hh' := aux false k
    change M.guard/2 * (Atlas.unit 0 * (tick M r).val) ≤ dist (Atlas.chart (embed y) 0) (-z)
    change M.guard/2 * (Atlas.unit 0 * (tick M r').val) ≤ dist (Atlas.chart (embed y) 0) (-z) at hh'
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (unit_pos 0).le)
      (div_nonneg (zero_le_one.trans M.guard_pos) two_pos.le)) hh'
  · exact aux true k

private theorem paid_le (hf : Fit F) (hO : Plain O.word)
    (hh : (tick M r).val ≤ (tick M r').val)
    (h : Patch.Cut.Packed M (Patch.union (one M r i y) O))
    (h' : Patch.Cut.Packed M (Patch.union (one M r' i y) O)) :
    conversion p.δ (tick M r) y * globalAt p M (Patch.union (one M r i y) O) =
      conversion p.δ (tick M r') y * globalAt p M (Patch.union (one M r' i y) O) := by
  have hc := h'.safety.chosen_clear (guard M hf) F.ratio_ge h'.small
  unfold globalAt
  rw [Mixed.Magnetic.Raw.independence p hf h.safety M.spacing h.internal (Graph.chosen_norm ..)
    (clears M hh hc) h.small]
  exact scaled M p hf hO _ _ _

theorem paid (hf : Fit F) (hO : Plain O.word)
    (h : Patch.Cut.Packed M (Patch.union (one M r i y) O))
    (h' : Patch.Cut.Packed M (Patch.union (one M r' i y) O)) :
    conversion p.δ (tick M r) y * globalAt p M (Patch.union (one M r i y) O) =
      conversion p.δ (tick M r') y * globalAt p M (Patch.union (one M r' i y) O) := by
  rcases le_total (tick M r).val (tick M r').val with he|he
  · exact paid_le M p hf hO he h h'
  exact (paid_le M p hf hO he h' h).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
