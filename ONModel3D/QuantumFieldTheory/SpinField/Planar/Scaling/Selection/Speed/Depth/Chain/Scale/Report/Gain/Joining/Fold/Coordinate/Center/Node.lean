module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contract all interpolation nodes into the unit ball uniformly over moving detector directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Meet Real
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer Growth Position)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {a : ℕ → ℝ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {T : FormalMultilinearSeries ℝ X X} {x : X} {L : ℝ} {k j : ℕ}

def contraction (L : ℝ) := exp (-(2*L))

theorem small (hL : 0 ≤ L) : contraction L ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem unit (ht : ∀ i : Fin k, ‖T (i.val+1)‖ ≤ exp L)
    (hx : ‖x‖ ≤ 1) (hj : j ≤ k^2)
    (hl : (1+(k:ℝ))^3 ≤ L) :
    ‖curve k T x (contraction L*j)‖ ≤ 1 := by
  have hp := Real.add_one_le_exp L
  have hj' : (j:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hj
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hk₂ := sq_nonneg (k:ℝ)
  have hk₃ : 0 ≤ (k:ℝ)^3 := by positivity
  have hjE : (j:ℝ) ≤ exp L := by linarith only [hl,hp,hj',hk,hk₂,hk₃]
  have hkj : (k:ℝ)*j ≤ exp L := by
    linarith only [hl,hp,mul_le_mul_of_nonneg_left hj' hk,hk,hk₂]
  have hc : contraction L*j*exp L = (j:ℝ)/exp L := by
    rw [contraction,mul_right_comm,← exp_add,show -(2*L)+L = -L by ring,exp_neg,
      inv_mul_eq_div]
  have h₀ : 0 < contraction L := exp_pos _
  have h₁ : contraction L*j ≤ 1 := by
    have h₂ := div_le_one_of_le₀ hjE (exp_pos L).le
    have h₃ : 1 ≤ exp L := by apply Real.one_le_exp; linarith only [hl,hk,hk₂,hk₃]
    exact (le_mul_of_one_le_right (by positivity) h₃).trans (hc.trans_le h₂)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin k, (j:ℝ)/exp L) (sum_le_sum fun i _ => ?_) ?_
  · rw [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_nonneg (by positivity),← hc]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h₁)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (ht i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_one_of_le₀ hkj (exp_pos L).le

theorem nodes (ha : PositiveScale l a) (hR : Growth l (fun s => layer (R s)))
    (k B : ℕ) :
    ∀ᶠ s in l, ∀ z : ℤ, (z.natAbs:ℝ) ≤ B*window a s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ j : ℕ, j ≤ k^2 →
      ‖curve k (Window.direction R (fun _ => z) s) x (contraction (window a s)*j)‖ ≤ 1 := by
  apply Field.select ha B
  intro i
  have hw (j : Fin k) := Window.slow_exp ha ((Window.mild hR ha i) (j.val+1)).norm one_pos
  filter_upwards [eventually_all.mpr hw,ha.window_top.eventually_ge_atTop ((1+(k:ℝ))^3)]
    with s hs hL x hx j hj
  apply unit _ hx hj hL
  intro u
  simpa only [one_mul,Window.direction] using hs u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
