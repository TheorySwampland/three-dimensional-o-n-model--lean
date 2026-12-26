module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Scale
public import ONModel3D.StatisticalMechanics.Cylinder.Band.Result
import Mathlib.Tactic

/-! The normalized axial and diagonal heat costs suffice for the
replicated bound. The axial and diagonal exponents share the allowance
in equal parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Real Filter

variable {N L : ℕ+} {β ε : ℝ}

def Heat (N L : ℕ+) (β ε : ℝ) : Prop :=
  ∀ p : ℕ, (1/256:ℝ) * L.val ≤ p → p ≤ L.val →
    Cyclic.heat N L β p ≤ exp (ε * L.val) *
      Spectral.partition N L β L.val ^ ((2 * (p:ℝ))/L.val)

theorem estimate (hβ : 0 ≤ β) (hL : Even L.val)
    (ht : Shape.theta N L β 1 ≤ exp (ε / 2 * L.val)) (hh : Heat N L β (ε / 2)) :
    Estimate N L β 16384 ε := by
  intro d hd hdL k hk hkd
  have hdk : 16384*k ≤ d := by exact_mod_cast hkd
  obtain ⟨a,p,ha,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := scales hdL hk hdk
  refine ⟨a,?_,h₃,fun i => ?_⟩
  · exact h₂.trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_right a (by decide)))
  obtain ⟨hR,hu⟩ := ratio_conditions hp hd hdk h₅
  have hl : (1/256:ℝ)*L.val ≤ ((p*(4*a):ℕ) : ℝ) := by
    have h : (L.val:ℝ) ≤ 256 * ((p*(4*a):ℕ) : ℝ) := by exact_mod_cast h₆
    linarith only [h]
  have hb := diagonal hβ hL ha hp h₁ h₄ hR hu (exp_pos _) (hh _ hl h₇) i
  rw [price] at hb
  have ht₀ := (Shape.theta_pos N hβ hL (by decide : 0 < 1)).le
  refine (Slab.bound hβ hL hk (by omega) i d a).trans ?_
  refine ((mul_le_mul_of_nonneg_left (le_abs_self _) ht₀).trans
    (mul_le_mul ht hb (abs_nonneg _) (exp_pos _).le)).trans_eq ?_
  rw [← mul_assoc,← exp_add,show ε / 2 * L.val + ε / 2 * L.val = ε * L.val by ring]

theorem high_of_heat (hβ : 0 ≤ β)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths, Shape.theta N L β 1 ≤ exp (ε * L.val))
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in Shape.widths, Heat N L β ε) : High N β := by
  refine ⟨16384,by norm_num,fun ε hε => ?_⟩
  filter_upwards [Shape.even,ht _ (half_pos hε),hh _ (half_pos hε)] with L hL ha hb
  exact estimate hβ hL ha hb

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
