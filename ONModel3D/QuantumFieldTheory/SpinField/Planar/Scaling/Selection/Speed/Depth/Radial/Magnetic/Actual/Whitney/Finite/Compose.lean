module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Diagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divide the two numerator series by the same old partition series. Their exact relation uses the summed potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X]

theorem separate (x y b : ℝ) (n : ℕ) :
    b * ((x+y)^n / n.factorial) =
      ∑ i ∈ range (n+1), (y^i*b) * (x^(n-i) / (n-i).factorial) / i.factorial := by
  rw [add_comm x y,add_pow,divide_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (n.choose i:ℝ) * i.factorial * (n-i).factorial = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← mul_div_assoc,← mul_div_assoc (y^i*b),div_div,
    div_eq_div_iff (by positivity) (by positivity),← he]
  ring

theorem series_add (q : Law X) (H V f : X → ℝ) :
    diagonal (fun i => series q H (V^i*f)) = series q (H+V) f := by
  ext n
  simp only [diagonal_coeff,Meet.Taylor.series_coeff,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  let u (i : ℕ) (x : X) := (V x^i*f x) * (H x^(n-i) / (n-i).factorial) / i.factorial
  refine Eq.trans ?_ ((q.mean_sum (range (n+1)) u).symm.trans ?_)
  · exact sum_congr rfl fun i _ => by simp only [u,div_eq_mul_inv,Law.mean_mul_const]
  exact congrArg q.mean (funext fun x => (separate (H x) (V x) (f x) n).symm)

def updated (q : Law X) (H V f : X → ℝ) :=
  diagonal fun i => response q H (V^i*f)

theorem updated_eq (q : Law X) (H V f : X → ℝ) :
    updated q H V f = series q (H+V) f * (partition q H)⁻¹ := by
  unfold updated response
  rw [diagonal_mul,series_add]

theorem composition (q : Law X) (H V f : X → ℝ) :
    response q (H+V) f * updated q H V 1 = updated q H V f := by
  rw [updated_eq,updated_eq,← mul_assoc,
    show series q (H+V) 1 = partition q (H+V) from rfl,Meet.Taylor.multiply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
