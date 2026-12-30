module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Modes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Closing the Gram indices recovers the full transfer, its traces and norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double

open Matrix Finset
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator Classical

variable (β : Length.Band)
variable {X : Type} [Fintype X] (d : Double X)

theorem close_eq (n : ℕ) :
    Matrix.reindex (d.joined n) (d.joined n)
        (Layer.link (Layer.legs β n) (diagonal β d n) *
          (Layer.link (Layer.legs β n) (diagonal β d n))ᵀ) =
      Board.transfer β n (d.step 0) (d.step 1) := by
  have hcard : Fintype.card (X → Angular.Bits n) = Fintype.card (d.SpinTable n) ^ 2 := by
    rw [← Fintype.card_congr (d.joined n), Fintype.card_prod, pow_two]
  ext x y
  let u := (d.joined n).symm x
  let v := (d.joined n).symm y
  have hx : d.joined n u = x := (d.joined n).apply_symm_apply x
  have hy : d.joined n v = y := (d.joined n).apply_symm_apply y
  change (Layer.link (Layer.legs β n) (diagonal β d n) *
    (Layer.link (Layer.legs β n) (diagonal β d n))ᵀ) u v =
      (Fintype.card (X → Angular.Bits n) : ℝ)⁻¹ *
        (Kernel.half (β : ℝ) (Angular.canonical n) (d.step 0) (d.step 1) x *
          Kernel.vertical (β : ℝ) (Angular.canonical n) x y *
          Kernel.half (β : ℝ) (Angular.canonical n) (d.step 0) (d.step 1) y)
  rw [Layer.close]
  have hlegs (a b : d.SpinTable n) :
      (∑ j : d.SpinTable n, Layer.legs β n a j * Layer.legs β n b j) =
        Kernel.vertical (β : ℝ) (Angular.canonical n) a b := by
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Layer.legs_eq β n a b)
    ext j
    simp only [Finset.mem_univ]
  have hvertical :
      Kernel.vertical (β : ℝ) (Angular.canonical n) u.1 v.1 *
          Kernel.vertical (β : ℝ) (Angular.canonical n) u.2 v.2 =
        Kernel.vertical (β : ℝ) (Angular.canonical n) x y := by
    have h := (Layer.vertical_split β n d.side d.rev d.flip d.involutive u v).symm
    change _ = Kernel.vertical (β : ℝ) (Angular.canonical n) (d.joined n u) (d.joined n v) at h
    rwa [hx, hy] at h
  calc
    _ = diagonal β d n u * diagonal β d n v *
        Kernel.vertical (β : ℝ) (Angular.canonical n) x y :=
      congrArg (diagonal β d n u * diagonal β d n v * ·)
        ((congrArg₂ (· * ·) (hlegs u.1 v.1) (hlegs u.2 v.2)).trans hvertical)
    _ = _ := by
      rw [diagonal, diagonal, hx, hy, hcard, Nat.cast_pow, ← inv_pow]
      ring

variable (n : ℕ)

private theorem link_data :
    let T := reflected (layer β d n)
    let B := Board.transfer β n (d.step 0) (d.step 1)
    T.PosSemidef ∧ ‖T‖ = ‖B‖ ∧ ∀ m : ℕ, 0 < m → (T^m).trace = (B^m).trace :=
  Layer.transfer_eq (weight β d n) (Layer.legs β n) (Layer.openLegs β n (d.bind 1) (d.bind 0))
    (diagonal β d n) (d.joined n) _ (weight_eq β d n) (close_eq β d n)

private theorem data :
    let T := reflected (layer β d n)
    T.PosSemidef ∧ ‖T‖ = ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ∧
      ∀ m : ℕ+, (T^m.val).trace = Periodic.Z β n m (d.step 0) (d.step 1) := by
  obtain ⟨hp,hn,ht⟩ := link_data β d n
  exact ⟨hp,hn.trans (Board.transfer_norm β n _ _),
    fun m => (ht _ m.pos).trans (Board.transfer_trace β n m _ _)⟩

theorem transfer_data [e : DecidableEq X] :
    let T := reflected (layer β d n)
    T.PosSemidef ∧ ‖T‖ = ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ∧
      ∀ m : ℕ+, (T^m.val).trace = Periodic.Z β n m (d.step 0) (d.step 1) := by
  rw [show e = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact data β d n

variable [DecidableEq X]

open Real

theorem trace_active (L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    (Time.active (layer β d n) L g).trace = Periodic.Z β n t (d.step 0) (d.step 1) := by
  obtain ⟨hp,_,he⟩ := transfer_data β d n
  rw [Time.active_trace _ _ _ hp.isHermitian,← ht,he]

theorem time_bound (L t : ℕ+) (g : ℕ) (ht : t.val = 2*L.val+2*g)
    {C r : ℝ}
    (h : log (Periodic.Z β n (2*L) (d.step 0) (d.step 1)) -
        (2*L:ℕ+).val * log ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ≤ 2*(C*r)) :
    let ρ := ‖Periodic.transfer β n (d.step 0) (d.step 1)‖
    ρ^(2*g) / Periodic.Z β n t (d.step 0) (d.step 1) *
      ((reflected (layer β d n)) ^ (2*L.val)).trace ≤ exp (C*r)^2 := by
  intro ρ
  have hz := Periodic.Z_pos β n t (d.step 0) (d.step 1)
  have hp := Periodic.Z_pos β n (2*L) (d.step 0) (d.step 1)
  have hρ : 0 < ρ := Periodic.transfer_norm_pos β n _ _
  have he : ((reflected (layer β d n)) ^ (2*L.val)).trace =
      Periodic.Z β n (2*L) (d.step 0) (d.step 1) :=
    (transfer_data β d n).2.2 (2*L)
  have hh : 0 ≤ log (Periodic.Z β n t (d.step 0) (d.step 1) / ρ^t.val) :=
    (Periodic.log_bound β n t _ _).1
  rw [log_div hz.ne' (pow_ne_zero _ hρ.ne'),log_pow,ht,Nat.cast_add] at hh
  change log _ - ((2*L.val : ℕ):ℝ) * log ρ ≤ _ at h
  rw [he,← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) hp.ne',
    log_div (by positivity) hz.ne',log_pow,log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [hh,h]

theorem time_moment (m : ℕ+) {ε r : ℝ}
    (h : log (Periodic.Z β n m (d.step 0) (d.step 1)) -
        m.val * log ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ≤ ε*r/2) :
    let ρ := ‖Periodic.transfer β n (d.step 0) (d.step 1)‖
    (((reflected (layer β d n)) ^ m.val).trace / ρ^m.val)^2 ≤ exp (ε*r) := by
  intro ρ
  have hρ : 0 < ρ := Periodic.transfer_norm_pos β n _ _
  have hp := Periodic.Z_pos β n m (d.step 0) (d.step 1)
  rw [(transfer_data β d n).2.2 m,← log_le_log_iff (by positivity) (exp_pos _),
    log_pow,log_div hp.ne' (pow_ne_zero _ hρ.ne'),log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  dsimp only [ρ]
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
end
