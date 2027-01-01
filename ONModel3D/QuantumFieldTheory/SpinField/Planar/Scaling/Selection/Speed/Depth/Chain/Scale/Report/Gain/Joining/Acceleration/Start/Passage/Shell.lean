module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Anchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The selected insertion sphere in a contact shell is strictly inside the original leg and can be registered at its site. -/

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

variable {y : Point 2} {c : Fin 2}

theorem shell_clearance (h : Margins F T) (hf : Fit F) (hc : ClearAt F w q)
    (hy : (((w,q,c),n),y) ∈ F.shells T) :
    let v := F.husk T ((w,q,c),n)
    let s := bottom F.ratio q n
    v.1 ≠ 0 ∧ s.2.val / extent F T ≤ clearance v y ∧ clearance v y ≤ s.2.val := by
  have ht := h.contact hf hy
  rw [h.husk_eq]
  let s := bottom F.ratio q n
  let v := join w (join (ring s n) (leafAt F T s c))
  have hv : v.1 ≠ 0 := by
    change w.1+((ring s n).1+1) ≠ 0
    omega
  let j : Fin (leafAt F T s c).1 := ⟨0,Nat.one_pos⟩
  let i : Fin v.1 := Fin.natAdd w.1 (Fin.natAdd (ring s n).1 j)
  have he : v.2 i = (leafAt F T s c).2 j := by simp only [v,i,join,Fin.append_right]
  refine ⟨hv,clearance_ge hv (ht.lower hf hc n c),?_⟩
  have hu := clearance_le y i
  rw [he] at hu
  refine hu.trans (max_le ?_ ?_)
  · exact ht.near.le.trans (div_le_self s.2.property.le one_le_two)
  exact mul_le_of_le_one_left s.2.property.le (leaf_cluster F T s c).ratio

theorem shell_kept (h : Margins F T) (hf : Fit F) (hc : ClearAt F w q)
    (hq : Kept F b r x q) (hy : (((w,q,c),n),y) ∈ F.shells T) :
    Kept F b r x (F.around T.fine (F.husk T ((w,q,c),n)) y) := by
  obtain ⟨hn,_,hs⟩ := shell_clearance h hf hc hy
  have hl := (line_in F.ratio_ge q n).le
  have ht := h.contact hf hy
  have hm : 8 ≤ F.period^T.fine :=
    (show 8 ≤ 32*F.protect by linarith only [hf.one]).trans
      ((le_mul_of_one_le_right (mul_nonneg (by norm_num) (of_fit hf).pos.le)
        (h.hollow_one hf)).trans h.fine)
  refine hq.inside hf (ht.near.trans_le ((div_le_self
    (bottom F.ratio q n).2.property.le one_le_two).trans hl)) ?_
  exact (mul_le_mul_of_nonneg_right hm (F.around T.fine (F.husk T ((w,q,c),n)) y).2.property.le).trans
    ((around_le F T.fine hn y).trans (hs.trans hl))

theorem shell_price (h : Margins F T) (hf : Fit F) (hb : b ≤ 1) (hc : ClearAt F w q)
    (hq : Kept F b r x q) (hy : (((w,q,c),n),y) ∈ F.shells T) (η : Wide) :
    let v := F.husk T ((w,q,c),n)
    Slot.price F η.val (pad v (F.around T.fine v y)) ≤ anchorCost F T * Slot.price F η.val v := by
  obtain ⟨hn,_,hs⟩ := shell_clearance h hf hc hy
  refine anchor_price F T hn (hs.trans ((line_in F.ratio_ge q n).le.trans ?_)) η
  have hr : 0 < q.2.val := q.2.property
  linarith only [hq.narrow hf hb,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
