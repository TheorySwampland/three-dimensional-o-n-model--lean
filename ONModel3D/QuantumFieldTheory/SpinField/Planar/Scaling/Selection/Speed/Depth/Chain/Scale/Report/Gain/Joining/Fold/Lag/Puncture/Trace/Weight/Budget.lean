module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a gross bound on the propagated inputs before choosing the tolerance. The height of the inserted input includes the cubic normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight

open Filter Real WordJet
open Expense (Price)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k c : ℕ} {α C ε M K B η μ G h : ℝ} {p : Site}
    {w : Price ν m ε}

def bound (c L : ℕ) (G : ℝ) := 6*c+3+3*L+G

theorem bound_one (c L : ℕ) (hG : 0 ≤ G) : 1 ≤ bound c L G := by
  unfold bound
  linarith only [Nat.cast_nonneg (α := ℝ) c,Nat.cast_nonneg (α := ℝ) L,hG]

theorem gross (hj : 1 ≤ j) (c L : ℕ) (G : ℝ)
    (hh : 1 ≤ h) (hv : h ≤ exp (L*(j:ℝ))) :
    Route.gross (c*j) (h^3*exp (G*j)) ≤ exp (bound c L G*j) := by
  have h₁ : (1:ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have h₂ : (3:ℝ) ≤ exp 3 :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₃ := zero_le_one.trans hh
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h₂ (2*(c*j)+1)
  have hi := pow_le_pow_left₀ h₃ hv 3
  refine (mul_le_mul he (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp,bound]
  push_cast
  linarith only [h₁]

def target (G μ : ℝ) := μ+2*G+1

theorem target_pos (hG : 1 ≤ G) (hμ : 0 ≤ μ) : 0 < target G μ := by
  unfold target
  linarith only [hG,hμ]

theorem small (hG : 1 ≤ G) (hK : K ≤ exp (G*j)) :
    exp (-target G μ*j)*K ≤ exp (-μ*j) := by
  refine (mul_le_mul_of_nonneg_left hK (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,target]
  linarith only [mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) j),Nat.cast_nonneg (α := ℝ) j]

theorem tail (G μ : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ K ≥ (0:ℝ), K ≤ exp (G*j) →
      Route.tail k (exp (-target G μ*j)) K ≤ exp (-μ*j) := by
  have he := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually_ge_atTop (11^(k+1)*128*((k:ℝ)+1))] with j hj K h₀ hK
  change 11^(k+1)*128*((k:ℝ)+1) ≤ exp j at hj
  rw [Route.tail,Route.penalty,← mul_assoc,← mul_assoc,← mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hj (exp_pos _).le)
    (pow_le_pow_left₀ h₀ hK 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [← exp_natCast_mul,← exp_add,← exp_add,target]
  push_cast
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight
end
