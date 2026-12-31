module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Shift
import Mathlib.Tactic

/-! Move both endpoints in the normalized kernel. The routes may overlap.
The common set of visited sites is charged once in the shrinkage cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : I → I → ℝ} {c x : I → ℝ} {B β t : ℝ} {n : ℕ}
    {E : I → I → Prop} {i j k l : I} {S U V : Finset I}

theorem drag (d : Data A c B) (hβ : 0 < β) (hE : ∀ i k, E i k → β ≤ A i k)
    (hn : 0 < n) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (p : Sign.Route E i k U) (q : Sign.Route E j l V)
    (hU : U ⊆ S) (hV : V ⊆ S) (ht : Real.exp (-t) ≤ M A c x k l) :
    Real.exp (-(toll β B n * (S.card + 1) + t / n)) *
      Sign.weight x U * Sign.weight x V * M A c x k l ≤ M A c x i j := by
  have hu := weight_nonneg x U
  have hv := weight_nonneg x V
  have he := entry_nonneg d.symm d.edge d.source k l (dilate S (-(n:ℝ)⁻¹) x)
  rw [M, M, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mass_pos x).le
  refine (mul_le_mul_of_nonneg_left (d.shrink hx hx' S k l ht hn)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hu) hv)).trans ?_
  refine le_trans ?_ (d.drag_pair hβ hE hn hx p q hU hV)
  have hr := reduction hβ d.pos hn S.card t
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hu) hv) he)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
