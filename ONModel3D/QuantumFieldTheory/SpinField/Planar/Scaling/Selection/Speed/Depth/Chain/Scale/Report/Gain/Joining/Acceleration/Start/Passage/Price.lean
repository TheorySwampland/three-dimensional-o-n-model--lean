module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Bill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exterior remains registered at the fixed cutoff. The inside is evaluated once with its own diameter and can be discarded as a scalar. -/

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

def pairCost (F : Frame κ) :=
  Bill.limit F.ratio.val F.cost 1
    ((1 + fee F.ratio.val (capSize F) 1 (1/(F.ends.unit.val/8))) +
      extra F (capSize F) (F.ends.unit.val/8) + split F)
    ((1+capSize F)+(1+capSize F)+3)

theorem pairCost_pos (F : Frame κ) : 0 < pairCost F :=
  mul_pos (mul_pos one_pos (Bill.multiplier_pos F.ratio.property _ _)) (Real.exp_pos _)

theorem pair_compare (η : Wide)
    (h : Bill.Paid F.ratio.val F.cost K 1 (bill F.ratio.val v + fixed F u) (fixed F w)) :
    Slot.price F η.val u * F.diagram.level η v ≤ K * Slot.price F η.val w := by
  let A := bill F.ratio.val v + fixed F u
  let B := fixed F w
  have he : Slot.price F η.val u * F.diagram.level η v =
      A.amp F.ratio.val F.cost * Real.exp (η.val * A.size) := by
    dsimp only [A]
    rw [Bill.amp_add,mul_comm]
    change F.diagram.amp v * Real.exp (η.val * F.diagram.size v) *
      ((fixed F u).amp F.ratio.val F.cost * Real.exp (η.val * Slot.size F u)) =
      _ * Real.exp (η.val * (F.diagram.size v + Slot.size F u))
    rw [mul_add,Real.exp_add,mul_mul_mul_comm]
    rfl
  have hv : η.val * (A.size - B.size) ≤ max 0 (A.size - B.size) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) η.nonneg).trans
      (mul_le_of_le_one_left (le_max_left _ _) η.le_one)
  rw [Bill.Paid,abs_one,one_mul] at h
  rw [he]
  change _ ≤ K * (B.amp F.ratio.val F.cost * Real.exp (η.val * B.size))
  rw [← mul_assoc K,← div_le_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub,← mul_sub]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv)
    (Bill.amp_pos F.ratio.property F.cost_pos A).le).trans h

theorem pair_price (hc : Room.Cut F.protect F.ratio.val w s n a) (hf : Fit F)
    (hw : Carrier F b r X w) (hb : b ≤ 1) (i j : Fin F.ends.count) (η : Wide) :
    Slot.price F η.val (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner j).at F.ends.unit s)) *
    F.diagram.level η (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) ≤
      pairCost F * Slot.price F η.val w := by
  obtain ⟨_,_,hx⟩ := kept hc hw
  have hs := hx.narrow hf hb
  have hv := ((fits_outer hf i).wide hf (outer_size F i) s).replace F.ratio_ge
    (innerPart F.ratio.val s w)
  have hu := replace_loss ((fits_inner hf j).wide hf (inner_size F j) s) hs
    (outerPart F.ratio.val F.ratio.property s w)
  have hl := (hv.add hu).trans (partition (hc.divide (by linarith only [hf.protect])) hs)
  exact pair_compare η (hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
