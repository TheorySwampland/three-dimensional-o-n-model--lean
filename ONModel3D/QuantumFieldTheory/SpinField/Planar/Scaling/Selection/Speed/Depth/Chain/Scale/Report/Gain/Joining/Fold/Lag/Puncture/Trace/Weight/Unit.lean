module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize by the actual two-point unit of the leg. Changing from the terminal annulus to its reference distance costs only a fixed factor. -/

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

def initial (ν : State) (L d j : ℕ) (μ : ℝ) := exp (μ*j)/unit ν L d

theorem initial_pos (w : Price ν m ε) (L d j : ℕ) (μ : ℝ) : 0 < initial ν L d j μ :=
  div_pos (exp_pos _) (unit_pos w.growth ..)

theorem align (w : Price ν m ε) (L d l j : ℕ) (μ : ℝ) :
    initial ν L d j μ*unit ν L l =
      exp (μ*j)*(leg ν (width L*l)/leg ν (width L*d)) := by
  have h₀ := leg_pos w.growth.free L
  have h₁ := leg_pos w.growth.free (d*width L)
  rw [initial,unit,unit,Nat.mul_comm (width L) l,Nat.mul_comm (width L) d]
  field_simp

theorem initial_one (w : Price ν m ε) (hμ : 0 ≤ μ) (hR : R ≤ d) (L j : ℕ) :
    1 ≤ initial ν L d j μ*unit ν L R := by
  have hm := mul_le_mul_of_nonneg_left (Route.unit_decreases w.growth hR L)
    (initial_pos w L d j μ).le
  refine le_trans ?_ hm
  rw [initial,div_mul_cancel₀ _ (unit_pos w.growth ..).ne']
  exact one_le_exp (by positivity)

theorem initial_high (w : Price ν m ε) (hR : 0 < R) (hRd : R ≤ d)
    (hd : (d:ℝ) ≤ C*R) (L j : ℕ) (μ : ℝ) :
    initial ν L d j μ*unit ν L R ≤ exp (μ*j)*(w.C*C) := by
  rw [align w]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (leg_pos w.growth.free _)).mpr ?_)
    (exp_pos _).le
  refine Expense.compare w.growth (Nat.mul_pos (width_pos L) hR) (Nat.mul_le_mul_left _ hRd) ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem price (w : Price ν m ε) (hμ : 0 < μ) (hs : 4*ε*c ≤ μ/2) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ {d R : ℕ}, 0 < R → R ≤ d → (d:ℝ) ≤ C*R →
      ∀ L : ℕ, Route.price w (c*j) (initial ν L d j μ)*unit ν L R ≤ exp (3*μ*j) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(h.const_mul_atTop (half_pos hμ)).eventually_ge_atTop (2*ε*w.q),
    (tendsto_exp_atTop.comp (h.const_mul_atTop hμ)).eventually_ge_atTop (w.C*C)]
    with j hj hc d R hR hRd hd L
  have h₀ : exp (2*ε*((2*(c*j)+w.q:ℕ):ℝ)) ≤ exp (μ*j) := by
    rw [exp_le_exp]
    push_cast
    linarith only [hj,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) j)]
  have h₁ := (initial_high w hR hRd hd L j μ).trans
    (mul_le_mul_of_nonneg_left hc (exp_pos (μ*j)).le)
  rw [Route.price,mul_assoc]
  refine (mul_le_mul h₀ h₁
    (mul_nonneg (initial_pos w ..).le (unit_pos w.growth ..).le) (exp_pos _).le).trans_eq ?_
  change exp (μ*j)*(exp (μ*j)*exp (μ*j)) = _
  rw [← exp_add,← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Weight
end
