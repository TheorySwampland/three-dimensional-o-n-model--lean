module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Budget
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Drag
import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Adj
import Mathlib.Tactic

/-! For paths of bounded length, one shrinkage suffices. Each endpoint
pays at most the inverse of the diagonal lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : I → I → ℝ} {c x : I → ℝ} {B β s : ℝ} {J : ℕ}
    {E : I → I → Prop} {i j y : I} {S U V : Finset I}

theorem drag_weight_of_data (d : Data A c B) (hβ : 0 < β)
    (hE : ∀ i k, E i k → β ≤ A i k) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hJ : S.card ≤ J) (hy : Real.exp (-s) ≤ M A c x y y)
    (q : Sign.Route E i y U) (q' : Sign.Route E j y V) (hU : U ⊆ S) (hV : V ⊆ S) :
    Sign.weight x U * Sign.weight x V ≤
      Real.exp (toll β B 1 * (J + 1)) * Real.exp (2*s) * M A c x i j := by
  let f (k : ℕ) := Real.exp (-(toll β B 1 * (k + 1) + s / ((1:ℕ):ℝ)))
  have hf (k) : 0 ≤ f k := (Real.exp_pos _).le
  have he : f J ≤ f S.card := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr hJ) (1:ℝ)) (toll_pos hβ d.pos (by decide : 0 < 1)).le
    linarith only [h]
  have hu := weight_nonneg x U
  have hv := weight_nonneg x V
  rw [← Real.exp_add, ← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  refine le_trans ?_ (drag d hβ hE (by decide : 0 < 1) hx hx' q q' hU hV hy)
  refine (le_of_eq ?_).trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hu) hv) hy (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (hf _) hu) hv))
  rw [show -(toll β B 1 * (J + 1) + 2*s) =
    -(toll β B 1 * (J + 1) + s / ((1:ℕ):ℝ)) + -s by push_cast; ring, Real.exp_add]
  unfold f
  ring

def cost (β : ℝ) (J : ℕ) := Real.exp (toll β (budget β) 1 * (J + 1))

theorem cost_pos (β : ℝ) (J : ℕ) : 0 < cost β J := Real.exp_pos _

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {h : ℝ} {x : T → ℝ} {i j y : T} {S U V : Finset T}

omit [Fintype T] in
theorem edge (hβ : 0 < β) (p : Site →+ T) (i j : T)
    (h : 0 < interaction β p i j) : β ≤ interaction β p i j := by
  obtain ⟨v,hv,he⟩ := Geometry.lift (u := 0) p i (j := j)
    (β := β) (by simpa using h)
  simpa only [he, map_zero, add_zero] using hv.map hβ p i

theorem drag_weight (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h) (hu : h ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hJ : S.card ≤ J)
    (hy : Real.exp (-s) ≤ M (interaction β p) (fun _ => h) x y y)
    (q : Sign.Route (fun a b => 0 < interaction β p a b) i y U)
    (q' : Sign.Route (fun a b => 0 < interaction β p a b) j y V) (hU : U ⊆ S) (hV : V ⊆ S) :
    Sign.weight x U * Sign.weight x V ≤
      cost β J * Real.exp (2*s) * M (interaction β p) (fun _ => h) x i j :=
  drag_weight_of_data (data hβ p hh hu) hβ (edge hβ p) hx hx' hJ hy q q' hU hV

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
