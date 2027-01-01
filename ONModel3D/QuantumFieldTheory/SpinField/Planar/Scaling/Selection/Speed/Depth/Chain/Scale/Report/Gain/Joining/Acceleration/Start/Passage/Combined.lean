module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cap and the observation form one bounded cluster at the cut radius. One price accounts for the entire exterior and its additional observation. -/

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
variable {y : Point 2} {m : Fin F.ends.count}

open Start.Contact (fixed)

def edgeFloor (F : Frame κ) (T : Tuning κ) :=
  min (F.ends.unit.val/8) ((extent F T * reduction F T)⁻¹/8)

theorem edge_cluster (h : Ample F T K) (hf : Fit F) (hy : radius (y-s.1) < s.2.val)
    (i : Fin F.ends.count) :
    Cluster F.ratio.val (capSize F+1) 1 (edgeFloor F T) (wide s)
      (pad ((F.ends.inner i).at F.ends.unit s) (edge F T s y)) := by
  have hc := (fits_inner hf i).wide hf (inner_size F i) s
  have hr : 0 < s.2.val := s.2.property
  have he := extent_pos F T
  have hd := reduction_pos F T
  have hh := edge_fits h hf s
  have hl : edgeFloor F T ≤ F.ends.unit.val/8 := min_le_left ..
  have ht : 0 < F.ends.unit.val := F.ends.unit.property
  refine ⟨le_rfl,by unfold edgeFloor; positivity,hl.trans hc.ratio,
    (count_pad ..).trans hc.count,?_,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [pad_size]; exact Nat.succ_le_succ hc.size
  · cases j using Fin.addCases with
    | left j => simpa only [pad,join,Fin.append_left] using hc.center j
    | right j =>
      simp only [pad,join,Fin.append_right]
      change radius (y-s.1) ≤ 1*(8*s.2.val)
      linarith only [hy,hr]
  · cases j using Fin.addCases with
    | left j =>
      simp only [pad,join,Fin.append_left]
      exact (mul_le_mul_of_nonneg_right hl (wide s).2.property.le).trans (hc.first j)
    | right j =>
      simp only [pad,join,Fin.append_right]
      change edgeFloor F T*(8*s.2.val) ≤ (edgeUnit F T s).val
      refine (mul_le_mul_of_nonneg_right (min_le_right ..)
        (by positivity : 0 ≤ 8*s.2.val)).trans ?_
      rw [div_mul_eq_mul_div,show (extent F T * reduction F T)⁻¹ * (8*s.2.val) / 8 =
        (extent F T * reduction F T)⁻¹ * s.2.val by ring,inv_mul_le_iff₀ (mul_pos he hd)]
      exact edge_large F T s
  cases j using Fin.addCases with
  | left j => simpa only [pad,join,Fin.append_left] using hc.last j
  | right j =>
    simp only [pad,join,Fin.append_right]
    change (edgeUnit F T s).val ≤ 1*(8*s.2.val)
    linarith only [hr,hh]

theorem fixed_pad (F : Frame κ) (w v : Flow.Family) (q : Flow.Sphere) :
    fixed F (join w (pad v q)) = fixed F (pad (join w v) q) := by
  have hv : Below F.ratio.val (join w (pad v q)) (pad (join w v) q) :=
    ((Below.left _ w v).trans (old_pad _ q _)).join
      (((Below.right _ w v).trans (old_pad _ q _)).join (Below.right _ _ _))
  have hu : Below F.ratio.val (pad (join w v) q) (join w (pad v q)) :=
    ((Below.left _ _ _).join ((old_pad v q _).trans (Below.right _ _ _))).join
      ((Below.right _ v (seed q)).trans (Below.right _ _ _))
  have hg := (hv.gap 2).antisymm (hu.gap 2)
  have hc : (join w (pad v q)).1 = (pad (join w v) q).1 := by
    simp only [pad_size,join]; omega
  simp only [fixed,Slot.size,hg,hc,count_pad,count_join]

def edgeCost (F : Frame κ) (T : Tuning κ) :=
  Bill.limit F.ratio.val F.cost 1
    ((1 + fee F.ratio.val (capSize F) 1 (1/(F.ends.unit.val/8))) +
      extra F (capSize F+1) (edgeFloor F T) + split F)
    ((1+capSize F)+(1+(capSize F+1))+3)

theorem edgeCost_pos (F : Frame κ) (T : Tuning κ) : 0 < edgeCost F T :=
  mul_pos (mul_pos one_pos (Bill.multiplier_pos F.ratio.property _ _)) (Real.exp_pos _)

theorem edge_price (h : Ample F T K) (hf : Fit F)
    (hc : Room.Cut F.protect F.ratio.val w s n a) (hj : Kept F b r x s) (hb : b ≤ 1)
    (hy : ((outerPart F.ratio.val F.ratio.property s w,s),y) ∈ Motor.opposite F T false m)
    (i : Fin F.ends.count) (η : Wide) :
    Slot.price F η.val (pad (Motor.capped F false m
      (outerPart F.ratio.val F.ratio.property s w,s)) (edge F T s y)) *
      F.diagram.level η (Motor.capped F true i (innerPart F.ratio.val s w,s)) ≤
      edgeCost F T * Slot.price F η.val w := by
  have hs := hj.narrow hf hb
  have hv := ((fits_outer hf i).wide hf (outer_size F i) s).replace F.ratio_ge
    (innerPart F.ratio.val s w)
  have hu := replace_loss (edge_cluster h hf (show radius (y-s.1) < s.2.val from hy.1) m) hs
    (outerPart F.ratio.val F.ratio.property s w)
  rw [fixed_pad] at hu
  have hl := (hv.add hu).trans (partition (hc.divide (by linarith only [hf.protect])) hs)
  exact pair_compare η (hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
