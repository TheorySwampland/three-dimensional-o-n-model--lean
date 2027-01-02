module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay also for the first short segment, whose ratio can be up to sixteen times the block size. This avoids any exact divisibility restriction on the starting radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

def contraction (w : Price ν m ε) (L a d : ℕ) :=
  2*(w.W*leg ν (height L d)/leg ν (width L*a))

theorem positive (w : Price ν m ε) (L a d : ℕ) : 0 ≤ contraction w L a d := by
  have hW := zero_lt_one.trans_le w.bound
  have h₁ := leg_pos w.growth.free (height L d)
  have h₂ := leg_pos w.growth.free (width L*a)
  unfold contraction
  positivity

theorem ratio (w : Price ν m ε) (h : Position m j d p) (ha : 0 < a)
    (hs : 16*a ≤ d) (hd : d ≤ 16*w.step*a) (L : ℕ) :
    (contraction w L a d + 4*w.δ)*unit ν L a ≤ 9*exp (ε*w.q)*unit ν L d := by
  have h₀ := w.growth
  have hW := zero_lt_one.trans_le w.bound
  have hC := h₀.constant_pos
  have hδ := w.tolerance
  have h₁ := leg_pos h₀.free (a*width L)
  have h₂ := leg_pos h₀.free L
  have h₃ := (unit_pos h₀ L d).le
  have hχ : contraction w L a d * unit ν L a =
      2*w.W * (leg ν (height L d) / leg ν L) := by
    rw [contraction,unit,Nat.mul_comm (width L) a]
    field_simp
  have hx := (mul_le_mul_of_nonneg_left (Wedge.unit_height h₀ h L)
    (by positivity : 0 ≤ 2*w.W))
  have he : unit ν L a ≤ w.C * (16*(width m:ℝ)^w.q)*unit ν L d := by
    rw [unit,unit,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h₂.le
    refine Expense.compare h₀ (Nat.mul_pos ha (width_pos L))
      (Nat.mul_le_mul_right _ (by omega : a ≤ d)) ?_
    have hi : d * width L ≤ 16*width m^w.q*(a*width L) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hd
    exact_mod_cast hi
  have hy := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*w.δ)
  have hz := mul_le_mul_of_nonneg_right w.paid h₃
  have hc := mul_le_mul_of_nonneg_right w.charge h₃
  have hu := le_mul_of_one_le_left h₃
    (one_le_exp (mul_nonneg w.positive.le (Nat.cast_nonneg w.q)))
  rw [add_mul,hχ]
  linarith only [hx,hy,hz,hc,hu,h₃]

theorem payment (w : Price ν m ε) (h : Position m j d p) (ha : 0 < a)
    (hs : 16*a ≤ d) (hd : d ≤ 16*w.step*a) (hM : 1 ≤ M)
    (hcost : 18*M ≤ exp (ε*w.q))
    (hB : 0 ≤ B) (hb : 1 ≤ B*unit ν L a) (hK : η*K ≤ 1) :
    (contraction w L a d+4*w.δ)*(M*(B*unit ν L a)+η*K) ≤
      exp (2*ε*w.q)*B*unit ν L d := by
  have hχ := positive w L a d
  have hδ := w.tolerance
  have hm := zero_lt_one.trans_le hM
  have h₁ := one_le_mul_of_one_le_of_one_le hM hb
  have h₂ := ((hK.trans h₁) : η*K ≤ M*(B*unit ν L a))
  have h₃ := ratio w h ha hs hd L
  calc
    _ ≤ (contraction w L a d+4*w.δ)*(M*(B*unit ν L a)+M*(B*unit ν L a)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (by positivity)
    _ = 2*M*B*((contraction w L a d+4*w.δ)*unit ν L a) := by ring
    _ ≤ 2*M*B*(9*exp (ε*w.q)*unit ν L d) := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = 18*M*(exp (ε*w.q)*B*unit ν L d) := by ring
    _ ≤ exp (ε*w.q)*(exp (ε*w.q)*B*unit ν L d) :=
      mul_le_mul_of_nonneg_right hcost
        (mul_nonneg (mul_nonneg (exp_pos _).le hB) (unit_pos w.growth ..).le)
    _ = _ := by rw [← mul_assoc,← mul_assoc,← exp_add,show ε*w.q+ε*w.q = 2*ε*w.q by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
