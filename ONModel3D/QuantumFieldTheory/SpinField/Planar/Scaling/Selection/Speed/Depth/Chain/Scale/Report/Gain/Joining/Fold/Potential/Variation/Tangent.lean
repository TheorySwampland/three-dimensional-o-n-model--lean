module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Identify the first polynomial sample coefficient with differentiation along a real line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power (Form extract extract_sum)
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n d : ℕ}

theorem monomial (k : ℕ) (v : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ k • v) (if k = 1 then v else 0) 0 := by
  have h := (hasDerivAt_pow k (0:ℝ)).mul_const v
  cases k with
  | zero => simpa using h
  | succ k =>
    cases k with
    | zero => simpa using h
    | succ k => simpa using h

theorem tangent {P : E → ℝ} (h : Form d P) (hd : d ≤ n) (x y : E) :
    HasDerivAt (fun t : ℝ => P (x + t • y))
      (extract n 1 (fun t : ℝ => P (x + t • y))) 0 := by
  let v : Bool → E := fun b => if b then y else x
  let r : Bool → ℕ := fun b => if b then 1 else 0
  obtain ⟨L,hL⟩ := h.expand v r
  let k (w : Fin d → Bool) := ∑ i, r (w i)
  have hu (w : Fin d → Bool) : k w ≤ n := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i _
      unfold r
      split <;> omega
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hd
  have he : (fun t : ℝ => P (x + t • y)) = fun t => ∑ w, t^k w • L w := by
    funext t
    exact (congrArg P (by simp [v,r,add_comm] :
      x + t • y = ∑ b, t^r b • v b)).trans (hL t)
  rw [he,extract_sum hu,sum_filter]
  exact HasDerivAt.fun_sum (fun i _ => monomial (k i) (L i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
