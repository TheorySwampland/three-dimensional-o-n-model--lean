module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Splice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Transfer

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A common large budget and a common small loss suffice for all four tests and both cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)

variable {X Y Z : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {U g h : X → Direction} {f : X → ℝ} {k j d r : ℕ} {A B D E : ℝ}

def fullCost (k : ℕ) (A E : ℝ) := spliceCost k A A A A A E (fee k A A E E A A A A E E) E

theorem fee_le (ha : 32 ≤ A) (hk : (k:ℝ)+1 ≤ A) (he : 0 ≤ E) :
    fee k A A E E A A A A E E ≤ A^6*E := by
  have ha' : 0 ≤ A := by linarith
  unfold fee cutFee payment
  calc
    _ ≤ E+(A*(A*E+A*(A*E)*A)+E+
        A*(E*(A*A*A+A*A*A)*A+E*(A*A*A+A*A*A)*A)+(A*(A*E+A*(A*E)*A)+E)) := by
      gcongr
    _ ≤ A^6*E := by
      obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le ha
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem total_le (ha : 32 ≤ A) (hk : (k:ℝ)+1 ≤ A) (he : 0 ≤ E) (he' : E ≤ 1) :
    fullCost k A E ≤ A^15*E := by
  have ha' : 0 ≤ A := by linarith
  have hf : 0 ≤ fee k A A E E A A A A E E := by unfold fee cutFee payment; positivity
  have hd := mul_le_mul hk (fee_le ha hk he) hf ha'
  have h₀ := hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pow_nonneg ha' 6) he') ha')
  unfold fullCost spliceCost price
  calc
    _ ≤ 2*(A*E*A)+2*((A*(A^6*E))*A+(A*A+A*A^6)*(A*(A^6*E)))+
        2*(A*(2*A*E*(2*A))*A)+2*(A*E*A) := by
      gcongr _+2*(?_ * _+(_+?_)*?_)+_+_
    _ ≤ A^15*E := by
      obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le ha
      rw [← sub_nonneg]
      ring_nf
      positivity


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
