module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Ordinary free-bridge hits in the unnormalized spatial word
measure, with the full endpoint pair retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open NonGaussian Bridge
open NonGaussian.Threshold (betaChi_pos)
open Scaling.Record.Contact (word)
open scoped ENNReal Classical

def hit (N i : ℕ) (z : Site) (e : Site × Site) : ℝ≥0∞ :=
  ∑' w : List ↥(box N), if ∃ a ∈ w, a.val-z ∈ box (2^i)
    then word betaChi_pos.le N e w else 0

theorem hit_le (N i : ℕ) (z : Site) (e : Site × Site) :
    hit N i z e ≤ ∑' w, word betaChi_pos.le N e w := by
  refine tsum_le_tsum fun w => ?_
  split <;> simp

theorem hit_eq {N : ℕ} (i : ℕ) (z : Site) (a b : ↥(box N)) :
    hit N i z (a.val,b.val) =
      ∑' w : List ↥(box N), if ∃ x ∈ w, x.val-z ∈ box (2^i)
        then ordinary (freeGraph betaChi_pos.le (box N)) 1 a b w else 0 := by
  simp only [hit,word,dite_eq_left (And.intro a.property b.property)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
end
