module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert a fixed exponential cost in the selected depth into one power of the original speed. Its reserved test disk fits every physical observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Real WordJet PowerSeries
open Meet (PositiveScale)
open Lag.Recenter (room room_positive pay_room)
open Selection.Path.Move (Agree)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ}
    {p q p' q' : σ → Direction} {P Q : ℕ}

open Meet (depth window)
open Lag.Recenter (window_radius)
open Critical Reference

variable {C₀ : ℝ} {j D : ℕ}

theorem budget (ha : PositiveScale f a) {j : σ → ℕ}
    (hj : ∀ᶠ u in f, (j u:ℝ) ≤ D*window a u) (hc : 0 ≤ C₀) :
    ∃ P, ∀ᶠ u in f, exp (C₀*j u) ≤ debit a P u := by
  obtain ⟨P,hP⟩ := exists_nat_ge (2*C₀*D)
  refine ⟨P,?_⟩
  filter_upwards [hj,ha.pos,ha.window_top.eventually_ge_atTop 2] with u hu hp hs
  have hz := mul_le_mul_of_nonneg_right hP (show 0 ≤ window a u by linarith only [hs])
  rw [debit,← Real.exp_log hp,← Real.exp_natCast_mul,← Real.exp_neg,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hu hc).trans ?_
  have hl := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) P)
  unfold window at *
  linarith only [hz,hl]

def allowance (D : ℕ) : ℝ := (100*((D:ℝ)+1))⁻¹

theorem allowance_pos (D : ℕ) : 0 < allowance D := by unfold allowance; positivity

theorem enlarged {k : ℕ} {u : σ} (hs : 30 ≤ window a u)
    (hj : (j:ℝ) ≤ ((D:ℝ)+1)*window a u) :
    Lag.Recenter.radius a u ≤ Arm.test (allowance D) k j * room a u := by
  have he : allowance D / ((k:ℝ)+1) ≤ allowance D :=
    div_le_self (allowance_pos _).le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hx : allowance D / ((k:ℝ)+1) * j ≤ window a u / 100 := by
    refine ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hj (allowance_pos _).le)).trans_eq ?_
    unfold allowance
    field_simp
  rw [room,Meet.rate,window_radius,Lag.Recenter.radius,Meet.rate,Arm.test,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [hx,hs]

theorem scale_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X → Direction} (hp : Arm.Graded p) (k : ℕ) (r t : ℝ) (x : X) :
    testNorm k r (p (t • x)) = testNorm k (t*r) (p x) := by
  have he : p (t • x) = PowerSeries.rescale t (p x) := by
    ext i
    obtain ⟨L,hL⟩ := hp i
    rw [coeff_rescale,← hL,← hL,L.map_smul_univ (fun _ => t) (fun _ => x)]
    simp
  rw [he,Read.norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
