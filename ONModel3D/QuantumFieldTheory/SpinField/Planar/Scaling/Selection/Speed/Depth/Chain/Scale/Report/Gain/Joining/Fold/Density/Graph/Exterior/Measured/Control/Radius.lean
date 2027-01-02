module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Enclose the marked spheres and the outer template in their actual coordinates. Each extra shell increases the height by at most one logarithmic long step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}


theorem grown (F : Frame κ) (hq : Fits R q) (n : ℕ) :
    Fits (R+n*log F.ratio.val) (Room.top F.ratio q n) := by
  unfold Time.Fits
  rw [Room.top_val,Real.log_mul q.2.property.ne' (pow_ne_zero _ F.ratio.property.ne'),
    Real.log_pow]
  exact (abs_add_le _ _).trans (add_le_add hq (abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge))).le)

theorem annuli (F : Frame κ) (hq : Fits R q) (n : ℕ) :
    Enclosed F (R+n*log F.ratio.val) q.1 (Flow.ring q n) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    have hl := hq.mono (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg (n+1)) (Real.log_nonneg F.ratio_ge)))
    refine ⟨(Room.radial_zero q.1).le.trans (Real.exp_pos _).le,hl.bounds.1,?_⟩
    change q.2.val * F.ratio.val^n ≤ _
    have ht := (grown F hq (n+1)).bounds.2
    rw [Room.top_val] at ht
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge
      (Nat.le_succ n)) q.2.property.le).trans ht

def cost (F : Frame κ) (i : Fin F.ends.count) :=
  Time.fixedCost (F.ends.outer i) F.ends.unit

theorem cost_nonneg (F : Frame κ) (i : Fin F.ends.count) : 0 ≤ cost F i :=
  Time.fixedCost_nonneg ..

theorem outside (F : Frame κ) (hq : Fits R q) (i : Fin F.ends.count) (n : ℕ) (w : Flow.Family) :
    Enclosed F (cost F i + (R+n*log F.ratio.val)) q.1 (F.crown i ((w,q),n)) := by
  change Enclosed _ _ _ (reachOut _ _ _ (Room.bottom F.ratio q 1) n)
  rw [Room.crown_eq]
  exact ((annuli F hq n).mono (le_add_of_nonneg_left (cost_nonneg F i))).join
    ((grown F hq n).template F (F.ends.outer i) F.ends.unit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
