module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Gradient.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Whole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial sequence of growing trial cubes makes the exceptional mass vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

def outer (M C₀ L : ℕ) : ℕ := (C₀+M+2)*(L+1)^4

theorem outer_ge (M C₀ L : ℕ) : L ≤ outer M C₀ L := by
  unfold outer
  exact (Nat.le_succ L).trans ((le_self_pow₀ (Nat.succ_pos _) (by decide : 4 ≠ 0)).trans
    (Nat.le_mul_of_pos_left _ (by omega)))

theorem first_room (M C₀ L : ℕ) : C₀*L^4 ≤ outer M C₀ L :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem second_room (M C₀ L : ℕ) : M*L^4 ≤ outer M C₀ L :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem rate (M C₀ k : ℕ) (K : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℕ => 4*(K*(1+(outer M C₀ L:ℝ))^k*exp (-(c*L)))) atTop (𝓝 0) := by
  let Z := ((C₀+M+2:ℕ):ℝ)
  have hZ : 0 ≤ Z := Nat.cast_nonneg _
  have hu := (power_vanish (4*k) hc).const_mul ((1+Z)^k)
  rw [mul_zero] at hu
  have ht : Tendsto (fun L : ℕ => (1+(outer M C₀ L:ℝ))^k*exp (-(c*L))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun L => ?_) hu
    have h₀ : 1+(outer M C₀ L:ℝ) ≤ (1+Z)*(1+(L:ℝ))^4 := by
      rw [outer,Nat.cast_mul,Nat.cast_pow,show ((L+1:ℕ):ℝ) = 1+L by push_cast; ring]
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))) le_rfl
    rw [← mul_assoc,pow_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ k) (Real.exp_pos _).le
  simpa only [mul_zero,mul_assoc] using (ht.const_mul K).const_mul 4

variable [Nonempty A]

theorem field_limit (M C₀ : ℕ) (hh : Homogeneous p) (hd : 0 < d)
    (hf : Decays p 2 d D f) (hi : i ∈ box m) :
    Tendsto (fun L : ℕ => Layer.difference p i
      (field p f L (3*outer M C₀ L+2*L) (8*outer M C₀ L))) atTop (𝓝 (gradient hh f i)) := by
  have ht : Tendsto (fun L : ℕ => 3*L+1) atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ 3*L+1; omega) tendsto_id
  have hs := (touch_summable hh hd le_rfl hf m).hasSum.tendsto_sum_nat.comp ht
  rw [← touch_gradient hh hd le_rfl hf hi]
  refine (((Layer.difference p i).continuous.tendsto _).comp hs).congr' ?_
  filter_upwards [eventually_ge_atTop m] with L hL
  have := outer_ge M C₀ L
  exact (touches hh f hi (by omega) (by omega)).symm

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
