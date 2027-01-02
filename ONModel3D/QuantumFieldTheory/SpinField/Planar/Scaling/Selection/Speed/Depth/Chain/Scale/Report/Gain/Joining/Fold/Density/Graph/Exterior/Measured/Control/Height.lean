module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A single height allowance covers the original word, the marked word and its vacuum counterpart at every admissible shell. -/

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


def span (F : Frame κ) (B : ℝ) :=
  log 2 + (∑ i, cost F i) + B + B*log F.ratio.val

theorem radius_le (F : Frame κ) (i : Fin F.ends.count)
    (hw : 1 ≤ W) (hr : R ≤ B*W) (hn : (n:ℝ) ≤ B*W) :
    log 2 + (cost F i + (R+n*log F.ratio.val)) ≤ span F B * W := by
  have hk := single_le_sum (f := cost F) (fun j _ => cost_nonneg F j) (mem_univ i)
  have hc := (le_mul_of_one_le_right (add_nonneg (Real.log_nonneg one_le_two)
    (sum_nonneg (s := univ) (fun j _ => cost_nonneg F j))) hw)
  unfold span
  linarith only [hk,hc,hr,mul_le_mul_of_nonneg_right hn (Real.log_nonneg F.ratio_ge)]

theorem heights (hw : 1 ≤ W) (he : extent F (w,q) ≤ B*W) (hn : (n:ℝ) ≤ B*W)
    (i : Fin F.ends.count) :
    height F (join w (F.crown i ((w,q),n))) ≤ span F B * W ∧
      height F (F.crown i ((w,q),n)) ≤ span F B * W := by
  have hq := Time.fits_pad F w q
  let R := height F (pad w q)
  have hl : R ≤ cost F i + (R+n*log F.ratio.val) := by
    exact (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge))).trans
        (le_add_of_nonneg_left (cost_nonneg F i))
  have hh := (Time.height_nonneg F (pad w q)).trans hl
  have ht := outside F hq i n w
  have hv := radius_le F i hw he hn
  exact ⟨(((Time.enclosed_pad F w q).mono hl).join ht).bound hh |>.trans hv,
    (ht.bound hh).trans hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
