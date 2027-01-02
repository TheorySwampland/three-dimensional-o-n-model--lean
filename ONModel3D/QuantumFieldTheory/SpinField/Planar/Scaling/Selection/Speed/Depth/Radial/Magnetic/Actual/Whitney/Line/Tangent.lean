module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line.Weight
import Mathlib.Tactic.Ring

/-! The line integral of a sampled derivative is a finite algebraic identity, so no interchange of infinite sums with differentiation is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line

open Finset
open Actual.Update.Power (Form extract weight weight_power)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℝ E] {d n k : ℕ}

theorem monomial (k : ℕ) (a t : ℝ) :
    HasDerivAt (fun x : ℝ => (t+x)^k*a) ((k:ℝ)*t^(k-1)*a) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).const_add t).pow k).mul_const a

theorem quadrature {P : E → ℝ} (h : Form k P) (hk : k ≤ d+1) (u v : E) :
    ∑ i ∈ range (d+1), node d i *
      extract k 1 (fun x => P (u + (i:ℝ) • v + x • v)) =
      P (u+v) - P u := by
  let V : Bool → E := fun b => if b then v else u
  let r : Bool → ℕ := fun b => if b then 1 else 0
  obtain ⟨L,hL⟩ := h.expand V r
  let e (w : Fin k → Bool) := ∑ j, r (w j)
  have he (w : Fin k → Bool) : e w ≤ d+1 := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro j _
      unfold r
      split <;> omega
    simpa only [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hk
  have hv (t : ℝ) : P (u+t • v) = ∑ w, t^e w*L w := by
    refine (congrArg P (by simp [V,r,add_comm] :
      u+t • v = ∑ j, t^r j • V j)).trans ?_
    simpa only [e,smul_eq_mul] using hL t
  have hd (t : ℝ) : extract k 1 (fun x => P (u+t • v+x • v)) =
      ∑ w, (e w:ℝ)*t^(e w-1)*L w := by
    have hu := Potential.Variation.tangent h le_rfl (u+t • v) v
    have hs (x : ℝ) : P (u+t • v+x • v) = ∑ w, (t+x)^e w*L w := by
      rw [← hv,add_assoc,add_smul]
    have ht : HasDerivAt (fun x : ℝ => P (u+t • v+x • v))
        (∑ w, (e w:ℝ)*t^(e w-1)*L w) 0 := by
      simp_rw [hs]
      exact HasDerivAt.fun_sum fun w _ => monomial _ _ _
    exact hu.unique ht
  have hv₁ := hv 1
  have hv₀ := hv 0
  rw [one_smul] at hv₁
  rw [zero_smul,add_zero] at hv₀
  simp only [hd,mul_sum]
  rw [sum_comm,hv₁,hv₀,← sum_sub_distrib]
  exact sum_congr rfl fun w _ => integrate (he w) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line
end
