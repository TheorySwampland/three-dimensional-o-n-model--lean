module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Weight
import Mathlib.Tactic

/-! Each suffix carries at least the weight of the original path.
Scale the observable, so the estimate also holds at zero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h s D : ℝ} {J : ℕ} {x : T → ℝ} {i y : T} {S U : Finset T}

def charge (β : ℝ) (J : ℕ) := ((J:ℝ)+1)^2 * cost β J

theorem charge_pos (β : ℝ) (J : ℕ) : 0 < charge β J :=
  mul_pos (by positivity) (cost_pos β J)

theorem change (hβ : 0 < β) (p : Site →+ T) (hh : 0 < h) (hu : h ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hJ : S.card ≤ J)
    (hy : Real.exp (-s) ≤ M (interaction β p) (fun _ => h) x y y)
    (q : Sign.Route (fun a b => 0 < interaction β p a b) i y U) (hU : U ⊆ S)
    (w : T → ℝ) (hD : 0 ≤ D)
    (he : ∀ a ∈ S, ∀ b, 0 < interaction β p a b →
      (w a - w b)^2 * M (interaction β p) (fun _ => h) x a b ≤ D) :
    (Sign.weight x U)^2 * (w i - w y)^2 ≤ charge β J * Real.exp (2*s) * D := by
  let W := Sign.weight x U
  let F := cost β J * Real.exp (2*s)
  have hf : 0 ≤ F := mul_nonneg (cost_pos β J).le (Real.exp_pos _).le
  have hfd := mul_nonneg hf hD
  have hw : |W*w i - W*w y| ≤ U.card * Real.sqrt (F*D) := by
    refine q.change (Finset.Subset.refl U) (fun a => W*w a) ?_
    intro a ha b hab qa qb
    obtain ⟨U₁,h₁,q₁⟩ := qa
    obtain ⟨U₂,h₂,q₂⟩ := qb
    have h₀ : W^2 ≤ F * M (interaction β p) (fun _ => h) x a b := by
      rw [sq]
      exact (mul_le_mul (weight_anti hx hx' h₁) (weight_anti hx hx' h₂)
        (weight_nonneg ..) (weight_nonneg ..)).trans
          (drag_weight hβ p hh hu hx hx' hJ hy q₁ q₂ (h₁.trans hU) (h₂.trans hU))
    rw [← mul_sub, Real.le_sqrt (abs_nonneg _) hfd, sq_abs, mul_pow]
    refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (M _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (he a (hU ha) b hab) hf
  rw [← mul_sub] at hw
  have hb := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hfd] at hb
  have hc : (U.card:ℝ) ≤ (J:ℝ)+1 :=
    (Nat.cast_le.mpr ((Finset.card_le_card hU).trans hJ)).trans (le_add_of_nonneg_right zero_le_one)
  refine hb.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) hfd).trans_eq ?_)
  unfold F charge
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
