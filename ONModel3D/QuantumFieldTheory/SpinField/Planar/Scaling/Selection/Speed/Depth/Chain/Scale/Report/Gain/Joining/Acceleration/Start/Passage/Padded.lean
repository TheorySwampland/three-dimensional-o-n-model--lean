module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the insertion sphere is retained, charge it to the side containing its center. Only the exterior component uses the fixed cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Start.Contact (fixed)

theorem move_fixed (F : Frame κ) (w v : Flow.Family) (q : Flow.Sphere) :
    fixed F (pad (join w v) q) = fixed F (join (pad w q) v) := by
  have h₁ : Below F.ratio.val (pad (join w v) q) (join (pad w q) v) :=
    (((old_pad w q _).trans (Below.left _ _ _)).join (Below.right _ _ _)).join
      ((Below.right _ w (seed q)).trans (Below.left _ _ _))
  have h₂ : Below F.ratio.val (join (pad w q) v) (pad (join w v) q) :=
    (((Below.left _ w v).trans (old_pad _ q _)).join (Below.right _ _ _)).join
      ((Below.right _ w v).trans (old_pad _ q _))
  have hg := (h₁.gap 2).antisymm (h₂.gap 2)
  have hc : (pad (join w v) q).1 = (join (pad w q) v).1 := by
    simp only [pad_size,join]; omega
  simp only [fixed,Slot.size,hg,hc,count_pad,count_join]

variable (hc : Room.Cut F.protect F.ratio.val w s n a) (hf : Fit F)
    (hw : Carrier F b r X w) (hb : b ≤ 1)

include hc hf hw hb

theorem pair_left (hi : radius (q.1-s.1) < s.2.val) (hq : q.2.val ≤ s.2.val)
    (i j : Fin F.ends.count) (η : Wide) :
    Slot.price F η.val (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner j).at F.ends.unit s)) *
    F.diagram.level η (pad (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) q) ≤
      pairCost F * Slot.price F η.val (pad w q) := by
  obtain ⟨_,_,hx⟩ := kept hc hw
  have hs := hx.narrow hf hb
  have hv := ((fits_outer hf i).wide hf (outer_size F i) s).replace F.ratio_ge
    (pad (innerPart F.ratio.val s w) q)
  rw [← move_pad] at hv
  have hu := replace_loss ((fits_inner hf j).wide hf (inner_size F j) s) hs
    (outerPart F.ratio.val F.ratio.property s w)
  have hl := (hv.add hu).trans (partition
    (hc.divide_left (by linarith only [hf.protect]) hi hq) hs)
  exact pair_compare η (hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num))

theorem pair_right (ho : s.2.val ≤ radius (q.1-s.1))
    (i j : Fin F.ends.count) (η : Wide) :
    Slot.price F η.val (pad (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner j).at F.ends.unit s)) q) *
    F.diagram.level η (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) ≤
      pairCost F * Slot.price F η.val (pad w q) := by
  obtain ⟨_,_,hx⟩ := kept hc hw
  have hs := hx.narrow hf hb
  have hv := ((fits_outer hf i).wide hf (outer_size F i) s).replace F.ratio_ge
    (innerPart F.ratio.val s w)
  have hu := replace_loss ((fits_inner hf j).wide hf (inner_size F j) s) hs
    (pad (outerPart F.ratio.val F.ratio.property s w) q)
  rw [← move_fixed] at hu
  have hl := (hv.add hu).trans (partition
    (hc.divide_right (by linarith only [hf.protect]) ho) hs)
  exact pair_compare η (hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
