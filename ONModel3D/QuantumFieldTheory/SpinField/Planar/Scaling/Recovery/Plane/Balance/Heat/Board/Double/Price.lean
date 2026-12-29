module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Modes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The squared norm of the open periodic word is the full thermal
trace. The shorter active word and each integer coefficient moment
are priced by the same angular grid and the same transfer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open Pressure Real

variable {X : Type} [Fintype X] [DecidableEq X] (d : Double X) (n : ℕ)

theorem trace_active (L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    (Time.active (d.layer n) L g).trace = Thermal.Matrix.Z n t (d.step 0) (d.step 1) := by
  obtain ⟨hp,_,he⟩ := d.transfer_data n
  rw [Time.active_trace _ _ _ hp.isHermitian,← ht,he]

theorem time_bound (L t : ℕ+) (g : ℕ) (ht : t.val = 2*L.val+2*g)
    {C r : ℝ}
    (h : log (Thermal.Matrix.Z n (2*L) (d.step 0) (d.step 1)) -
        (2*L:ℕ+).val * log ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ≤ 2*(C*r)) :
    let ρ := ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖
    ρ^(2*g) / Thermal.Matrix.Z n t (d.step 0) (d.step 1) *
      ((reflected (d.layer n)) ^ (2*L.val)).trace ≤ exp (C*r)^2 := by
  intro ρ
  have hz := Thermal.Matrix.Z_pos n t (d.step 0) (d.step 1)
  have hp := Thermal.Matrix.Z_pos n (2*L) (d.step 0) (d.step 1)
  have hρ : 0 < ρ := Thermal.Matrix.transfer_norm_pos n _ _
  have he : ((reflected (d.layer n)) ^ (2*L.val)).trace =
      Thermal.Matrix.Z n (2*L) (d.step 0) (d.step 1) :=
    (d.transfer_data n).2.2 (2*L)
  have hh : 0 ≤ log (Thermal.Matrix.Z n t (d.step 0) (d.step 1) / ρ^t.val) :=
    (Thermal.Matrix.log_bound n t _ _).1
  rw [log_div hz.ne' (pow_ne_zero _ hρ.ne'),log_pow,ht,Nat.cast_add] at hh
  change log _ - ((2*L.val : ℕ):ℝ) * log ρ ≤ _ at h
  rw [he,← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) hp.ne',
    log_div (by positivity) hz.ne',log_pow,log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [hh,h]

theorem time_moment (m : ℕ+) {ε r : ℝ}
    (h : log (Thermal.Matrix.Z n m (d.step 0) (d.step 1)) -
        m.val * log ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖ ≤ ε*r/2) :
    let ρ := ‖Thermal.Matrix.transfer n (d.step 0) (d.step 1)‖
    (((reflected (d.layer n)) ^ m.val).trace / ρ^m.val)^2 ≤ exp (ε*r) := by
  intro ρ
  have hρ : 0 < ρ := Thermal.Matrix.transfer_norm_pos n _ _
  have hp := Thermal.Matrix.Z_pos n m (d.step 0) (d.step 1)
  rw [(d.transfer_data n).2.2 m,← log_le_log_iff (by positivity) (exp_pos _),
    log_pow,log_div hp.ne' (pow_ne_zero _ hρ.ne'),log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  dsimp only [ρ]
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
