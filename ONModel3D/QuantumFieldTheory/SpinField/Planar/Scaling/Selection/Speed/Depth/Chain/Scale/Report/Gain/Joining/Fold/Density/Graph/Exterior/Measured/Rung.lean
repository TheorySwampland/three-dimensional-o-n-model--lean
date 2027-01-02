module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Crown
import Mathlib.Tactic.Abel

/-! Identify the diagram bridging two moving template slots without imposing stationarity. The inner and outer slots may be read in either order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (erase packet)
open Touch (through rear)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) [Fintype κ] (b : Book κ)
    (L : Space J →ₗ[J] J) (G : Sphere → Matrix κ κ J)
    (U : Sphere → Space J →ₗ[J] J) (g : Sphere) (X : Space J)

open Reconcile.Dynamic (state evaluates rule)
open Flow.Mark.Tree (nodes nodes_join)
open Flow.Joint.Density
open Flow.Room (Enclosure)

variable {F g} {w : Flow.Family}
    (hf : Fit F) (p : Flow.Slot.Placement F (1/3)) (he : F.ends = b.ends)


def rung (F : Frame κ) (g : Sphere) (i j : Fin F.ends.count) (n : ℕ) : Flow.Family :=
  join (reachOut F.ratio F.ends.unit (F.ends.outer i) g n)
    ((F.ends.inner j).at F.ends.unit g)

omit [Fintype κ] in
theorem at_unit (i j : Fin F.ends.count) (n : ℕ) :
    rung F Frame.unit i j n = F.bridge i j (n+1) := rfl

include hf in
theorem flip {v : Flow.Family} (hv : Room.Proper F v) (hw : Room.Proper F w)
    (h : Room.Proper F (join v w)) :
    state b L G F (join v w) = state b L G F (join w v) := by
  have hd : FreePair F.protect F.ratio.val v w := by
    intro i j
    have hn : i.castAdd w.1 ≠ Fin.natAdd v.1 j := by
      intro he
      have h₀ := congrArg Fin.val he
      change i.val = v.1+j.val at h₀
      omega
    simpa only [join,Fin.append_left,Fin.append_right] using h.legal hn
  have ha := evaluates b L G hf h.legal
  have hb := evaluates b L G hf (Legal.join hw.legal hv.legal hd.swap)
  rw [nodes_join,Finset.union_comm] at ha
  rw [nodes_join] at hb
  exact ha.unique hb hf.one F.ratio_ge

include hf p in
theorem rung_state (hg : ∃ p : ℤ, g.2.val = F.period^p)
    (i j : Fin F.ends.count) (n : ℕ) :
    let q := (F.ends.inner j).at F.ends.unit g
    state b L G F (join q (F.crown i ((q,resize F.ratio g),n))) =
      state b L G F (rung F g i j n) := by
  intro q
  have h := Room.core_enclosure hf p hg j
  have he : F.sink 1 (resize F.ratio g) = g := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (Room.bottom F.ratio (resize F.ratio g) 1).2.val = _
    rw [Room.bottom_val,pow_one]
    exact inv_mul_cancel_left₀ F.ratio.property.ne' _
  rw [flip b L G hf h.proper (Room.crown_proper hf p h.power q i n) (h.crown hf p i n),
    Frame.crown]
  dsimp only
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured
end
