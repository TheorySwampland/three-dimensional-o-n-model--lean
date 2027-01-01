module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The right factor needs only lower orders whenever the left support is nonempty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {k i d e l n : ℕ} {E A B C R : ℝ} {x y z w : ℂ}
    {f g f' g' : ℂ → ℂ}

theorem Series.product (h : Series k d E A R f g) (h' : Series l e E B R f' g')
    (he : 0 ≤ E) (hr : 0 ≤ R) (hl : k ≤ l+d) (hn : k ≤ n) :
    Series k (d+e) E (2*(n+1:ℝ)*A*B) R (f*f') (g*g') := by
  have ha := h.nonneg
  have hb := h'.nonneg
  refine ⟨by positivity,h.first.mul h'.first,h.second.mul h'.second,fun i hi => ?_⟩
  rw [coeff_mul h.first h'.first,coeff_mul h.second h'.second]
  have hh (j : ℕ) (hj : j ∈ range (i+1)) :
      Pair E (2*A*B*R^(d+e+i)) (coeff f j * coeff f' (i-j)) (coeff g j * coeff g' (i-j)) := by
    have hji := mem_range.mp hj
    have hp := (h.bound j (by omega)).mul (h'.bound (i-j) (by omega)) he
    rw [show d+e+i = (d+j)+(e+(i-j)) by omega,pow_add,
      show 2*A*B*(R^(d+j)*R^(e+(i-j))) = 2*(A*R^(d+j))*(B*R^(e+(i-j))) by ring]
    exact hp
  refine (Pair.sum hh).mono he ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hin : (i:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hin (1:ℝ)) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
