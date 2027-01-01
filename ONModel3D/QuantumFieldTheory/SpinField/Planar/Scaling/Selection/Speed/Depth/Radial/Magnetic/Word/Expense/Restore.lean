module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore the unit radius once at the end of the chain, keeping both the magnitude and the absolute error at the required precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Critical hiding halfTurn
open Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Survey (thickness extentBox)
open Layout (smallBox budget outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j d b t r L k : ℕ} {K : Channel (width m) A} {p : Site}
    {β : Group3 →* Equiv.Perm A} {e : Group3 → Equiv.Perm I}
    {ν : State} {M N Z γ δ η ε : ℝ}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "W" => StateSpace A m j
local notation "Outside" => (Layout.outer m j d p : Set Site)ᶜ
variable {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J} {Q : Model (↥(box (extentBox m j)) → A)}
    {f : Fin 2 → I → Direction} {hc : Meet.Mixing.Interior K}

open Stress.Fixed.Construction.Mesh.Root
open NonGaussian (betaChi)
open Chain.Scale.Report.Gain (Flips)
open Recovery.Letter (Sensor)
open TreeJet.Elevation (height)
open Real

variable
    {w : Price ν m ε} {n : ℕ} {h : Position m j d p}
local notation "O" => Report A m j d p
local notation "E" => action β R.2

theorem restore (he : 0 < ε) (k j : ℕ) (v : Direction) :
    testNorm k 1 v ≤ exp (ε*j) * testNorm k (Arm.test ε k j) v := by
  refine (Refine.recover_radius (r := Arm.test ε k j) (exp_pos _) (TreeJet.test_le he k j) k v).trans
    (mul_le_mul_of_nonneg_right ?_ (apply_nonneg ..))
  rw [Arm.test,← exp_neg,← exp_natCast_mul,exp_le_exp,neg_mul,neg_neg,
    ← mul_assoc,← mul_div_assoc,mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by linarith only [he])) (Nat.cast_nonneg _)

theorem restore_sum (he : 0 < ε) {v : I → Direction}
    (hm : (∑ i, testNorm k (Arm.test ε k j) (v i)) ≤ η) :
    (∑ i, testNorm k 1 (v i)) ≤ exp (ε*j) * η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun _ _ => restore he _ _ _

theorem Forecast.restore (he : 0 < ε)
    {u : Fin 2 → Report A m j d p → Direction}
    (a : Forecast h hc β Q k (Arm.test ε k j) η P f u M 1)
    (hm : exp (ε*j)*M ≤ N) (ht : exp (ε*j)*η ≤ Z) :
    Forecast h hc β Q k 1 Z P f u N 1 := by
  refine ⟨a.colored,fun i z => (Expense.restore he k j _).trans
    ((mul_le_mul_of_nonneg_left (a.bound i z) (exp_pos _).le).trans hm),?_,?_⟩
  · intro J _ V hv i
    refine (restore_sum he (a.away hv i)).trans ?_
    rwa [mul_one,mul_one]
  intro i
  refine (restore_sum he (a.own i)).trans ?_
  rwa [mul_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
