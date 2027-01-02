module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Claim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
import Mathlib.Tactic.Ring

/-! The actual thin gate places its assigned ancestor and both strip endpoints inside the same exponential budget, even on an enlarged ambient cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Reference Finset TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open Survey (thickness stop extentBox hub blocks)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] {m g j B : ℕ} {S : Finset Site}
    {K : Channel (width m) A} {w : List Signal.Mark}

def anchor (m g j : ℕ) (p : Signal.Mark) :=
  ancestor m (stop m g (thickness 4 j) p.2.1+1) p.1

local notation "H₀" => thickness 4 j

theorem anchor_bound (p : Signal.Mark)
    (hp : ‖p.1‖ ≤ (Layout.smallBox m j:ℝ)) (hb : 1 < width m)
    (ht : stop m g H₀ p.2.1 + 1 ≤ j) :
    ‖anchor m g j p‖ ≤ (extentBox m j:ℝ) := by
  let r := blocks m g H₀ p
  have hr : r ≤ width m^j :=
    (show r ≤ width r by unfold width; omega).trans (by
      unfold r blocks
      rw [width_extent]
      exact Nat.pow_le_pow_right hb.le ht)
  have hsum : r + Layout.smallBox m j ≤ extentBox m j := by
    have hw := Block.width_pos m
    rw [Layout.smallBox,extentBox]
    refine (Nat.add_le_add_right hr _).trans ?_
    calc
      _ = (2 + 9*width m) * width m^j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hn : ‖center 0 r (anchor m g j p) - p.1‖ ≤ (r:ℝ) := by
    rw [norm_sub_rev,center,zero_add]
    exact mem_box_norm.mp (Survey.hub_close p)
  have hu := (norm_le_norm_sub_add (center 0 r (anchor m g j p)) p.1).trans (add_le_add hn hp)
  have he := Block.center_dist 0 r (anchor m g j p) 0
  rw [show center 0 r 0 = 0 by simp [center],dist_zero_right,sub_zero] at he
  rw [← Nat.cast_add] at hu
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (Block.width_pos r))).trans
    (he.ge.trans (hu.trans (Nat.cast_le.mpr hsum)))

theorem indexed (h : Expense.Record K g j w) (i : Survey.Index w)
    (hB : Layout.budget m 1 ≤ B) (hs : S ⊆ box (Probe.size B j)) :
    Range B j (stop m g H₀ (w.get i).2.1) H₀ (anchor m g j (w.get i)) S := by
  have hj : 1 ≤ j := by have := h.large'; omega
  have he := (Layout.extent_le m 1 hj).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (Nat.cast_nonneg j)))
  have ht : stop m g H₀ (w.get i).2.1 + 1 ≤ j :=
    Entry.thin_depth (h.position i) h.positive (h.parcel.gaps.2.2.2 i).1 (h.upper i)
  refine ⟨hs,?_,ht.trans (Nat.le_mul_of_pos_left _ (by unfold Layout.budget at hB; omega)),
    (Nat.cast_le.mpr ?_).trans he,
    (anchor_bound _ (h.position i).center_le h.base ht).trans he⟩
  · rw [thickness,max_eq_right hj]
    exact Nat.pow_le_pow_right hj (by decide)
  have hv := (Nat.le_mul_of_pos_left H₀ h.positive).trans
    (Nat.le_mul_of_pos_left _ (Block.width_pos m))
  exact hv.trans ((h.parcel.gaps.2.2.2 i).1.trans ((h.upper i).trans
    (Nat.mul_le_mul_right _ (by omega))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
