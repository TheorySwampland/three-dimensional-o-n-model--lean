module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform positive fraction of the polar gap survives the
transfer on integer walls and remains below the source exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical NonGaussian Set Real Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

def Control.polarCost (g : Control) :=
  g.C * exp ((2+4*g.δ)*g.span) * 2^(2+g.c)

theorem Control.polarCost_pos (g : Control) : 0 < g.polarCost := by
  have := g.pos
  unfold polarCost
  positivity

theorem Control.polar_power (g : Control) : 2+g.c ∈ Ioo (2:ℝ) (9/4) :=
  ⟨lt_add_of_pos_right _ g.rate,by unfold c; linarith only [g.gap.2]⟩

variable {ν : Grid.Law} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {T : ℝ}
    {g : Control} {n L : ℕ} {V : Fin 3 → Observable}

theorem Access.polar_wall (h : Access g ν Y O T) (hn : 0 < n) (hl : 2*n ≤ L)
    (ha : T ≤ log (2*(n:ℝ))) (hY : ∀ x ∈ Icc (log (2*(n:ℝ))) (log L), Y x ∈ O)
    (hV : ∀ i, Reading ν (n:ℝ) (V i)) (hp : Polar V) (i : Fin 3) :
    prediction (V i) L ≤ g.polarCost * ((n:ℝ)/L)^(2+g.c) * m (2*(n:ℝ)) V := by
  have hl' : 0 < L := by omega
  have hn' : 0 < 2*(n:ℝ) := by positivity
  have hL : 0 < (L:ℝ) := by positivity
  have hm : 2*(n:ℝ) ≤ L := by exact_mod_cast hl
  have hv : ∀ j, Reading ν (exp (log (2*(n:ℝ)))/2) (V j) := by
    rw [exp_log hn',mul_div_cancel_left₀ _ two_ne_zero]
    exact hV
  have ht := h.polar_transfer ha (log_le_log hn' hm) hY hv hp
  rw [exp_log hL,exp_log hn'] at ht
  have he : exp (-(2+4*g.δ)*(log L - log (2*(n:ℝ)))) =
      (2*(n:ℝ)/L)^(2+4*g.δ) := by
    rw [rpow_def_of_pos (by positivity),log_div hn'.ne' hL.ne']
    congr 1
    ring
  rw [he] at ht
  have hr : (2*(n:ℝ)/L)^(2+4*g.δ) ≤ (2*(n:ℝ)/L)^(2+g.c) :=
    rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hL).mpr hm)
      (by unfold Control.c; linarith only [g.gap.1])
  have h₀ := prediction_le_m (L:ℝ) V i
  rw [Nat.floor_natCast] at h₀
  refine (h₀.trans ht).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (exp_pos _).le) (m_nonneg ..)) g.pos.le).trans_eq ?_)
  rw [mul_div_assoc,mul_rpow (by positivity) (by positivity)]
  unfold Control.polarCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
