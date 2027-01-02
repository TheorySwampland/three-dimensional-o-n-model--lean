module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Point
import Mathlib.Tactic.Linarith

/-! Moving the origins changes the integer center by at most two.
The unused part of the original small box absorbs both that shift
and the margin needed for the next physical operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready Apart)
open TreeJet.Layout (point diameter smallBox Placed)
open Survey (Index)
open Contact (marks Words)
open Target (atom atom_mem)
open scoped Classical

set_option maxHeartbeats 750000

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j : ℕ} {t : F.Tone}
    {w : Words t} {ε : ℝ} {v : List Signal.Mark} {ρ : Spacing}

variable (h : List.Forall₂ Nearby (marks b t j w) v) (hw : Ready ε t j w)

include h hw

theorem at_point (i : Index v) :
    Nearby (point b t j (atom w (order h i))) (v.get i) := by
  rw [← Layout.located hw (order h i)]
  exact entry h i

theorem apart {i k : Index v} (hne : i ≠ k) :
    Apart F.ratio.val ε (scene t) (atom w (order h i)) (atom w (order h k)) := by
  have hn : w.toList.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hw.safe.nodup)
  refine hw.safe.apart _ (atom_mem (order h i)) _ (atom_mem (order h k)) ?_
  exact fun e => hne ((order h).injective ((Target.numbering b j w).injective (hn.get_inj_iff.mp e)))

theorem space (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hj : 25*width m ≤ j) (hmax : ∀ k, ((marks b t j w).get k).2.1 ≤ width m*width m^j) (i : Index v) :
    ‖(v.get i).1‖ + ((v.get i).2.1:ℝ) + 6*(width m:ℝ) ≤ smallBox m j := by
  have hb := Nat.one_lt_cast (α := ℝ) |>.mp (F.period_gt.trans_eq hm)
  have ha : 3 + 6*width m ≤ width m^j := by
    refine (show 3+6*width m ≤ 8*width m by omega).trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (width_pos m) (by omega : 4 ≤ j))
    rw [pow_succ _ 3]
    exact Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left hb 3))
  have h₁ := Reconcile.Shift.location hm hA hw (order h i)
  have h₂ := norm_sub_norm_le (v.get i).1 ((marks b t j w).get (order h i)).1
  rw [norm_sub_rev] at h₂
  have h₃ : ((v.get i).2.1:ℝ) ≤ ((width m*width m^j:ℕ):ℝ) := by
    rw [(entry h i).size]
    exact_mod_cast hmax (order h i)
  have h₄ : ((1+8*width m*width m^j:ℕ):ℝ)+2+((width m*width m^j:ℕ):ℝ)+6*(width m:ℝ) ≤
      smallBox m j := by
    exact_mod_cast (by unfold smallBox; rw [add_mul,one_mul]; linarith only [ha] :
      1+8*width m*width m^j+2+width m*width m^j+6*width m ≤ smallBox m j)
  linarith only [h₁,h₂,h₃,h₄,(entry h i).2]

theorem placed (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hj : 25*width m ≤ j) (hmax : ∀ k, ((marks b t j w).get k).2.1 ≤ width m*width m^j)
    (hp : ∀ k, Placed m 1 j (diameter ρ ((marks b t j w).get k)) ((marks b t j w).get k).1) (i : Index v) :
    Placed m 1 j (diameter ρ (v.get i)) (v.get i).1 := by
  have hs := space h hw hm hA hj hmax i
  rw [(entry h i).diameter]
  refine ⟨(hp _).fits,?_,hj,le_rfl⟩
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
