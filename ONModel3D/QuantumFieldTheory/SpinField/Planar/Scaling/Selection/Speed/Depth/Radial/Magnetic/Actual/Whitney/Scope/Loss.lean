module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Slowly growing radii absorb every fixed polynomial loss. These estimates apply on the time slice and on its product with the radius parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope

open Filter Asymptotics Finset Real
open Meet (PositiveScale window)
open Meet.Green (Slow rate_pos rate_small)
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Classical Topology

variable {I : Type} {l : Filter I} {y f g : I → ℝ} {r s : I → ℕ}
    {δ C : ℝ} {k a b : ℕ}

theorem slow_le (hy : PositiveScale l y) (hf : Slow l y f) (hδ : 0 < δ) :
    ∀ᶠ i in l, f i ≤ (y i)^(-δ) := by
  have h := half_pos hδ
  obtain ⟨C,hC,hc⟩ := (hf _ h).exists_pos
  have ht := (rate_small hy h).const_mul (C*exp δ)
  rw [mul_zero] at ht
  filter_upwards [hc.bound,hy.pos,ht.eventually_le_const one_pos] with s h₀ hs h₁
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le] at h₀
  refine ((Real.le_norm_self _).trans h₀).trans ?_
  have he : C * Meet.rate y (-(δ/2)) s =
      (C*exp δ*Meet.rate y (δ/2) s) * (y s)^(-δ) := by
    rw [Real.rpow_def_of_pos hs,Meet.rate,Meet.rate,window,mul_assoc,
      ← Real.exp_add,mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hs.le _) h₁

theorem pay (hy : PositiveScale l y) (hf : Slow l y f) (h : a < b) :
    ∀ᶠ i in l, f i * y i^b ≤ y i^a := by
  filter_upwards [slow_le hy hf one_pos,hy.pos,hy.zero.eventually_le_const one_pos] with i hv hp hu
  rw [Real.rpow_neg_one] at hv
  refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hp.le _)).trans ?_
  rw [inv_mul_le_iff₀ hp,mul_comm,← pow_succ]
  exact pow_le_pow_of_le_one hp.le hu h

theorem slow_of_le (h : Slow l y g) (he : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ g i) :
    Slow l y f := by
  intro ε hε
  refine IsBigO.trans (g := g) (IsBigO.of_norm_eventuallyLE ?_) (h ε hε)
  filter_upwards [he] with i hi
  rw [Real.norm_of_nonneg hi.1]
  exact hi.2

theorem radius_cost (hy : PositiveScale l y) (hr : Slow l y (fun i => (r i:ℝ)))
    (C : ℝ) (a : ℕ) :
    Slow l y (fun i => C*(1+(r i:ℝ))^a) :=
  (slow_const hy C).mul (slow_pow hy (slow_add (slow_const hy 1) hr) a)

theorem cost_le (hy : PositiveScale l y) (hr : Slow l y (fun i => (r i:ℝ)))
    (C : ℝ) (a : ℕ) (h : k < b) :
    ∀ᶠ i in l, C*(1+(r i:ℝ))^a * y i^b ≤ y i^k :=
  pay hy (radius_cost hy hr C a) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope
end
