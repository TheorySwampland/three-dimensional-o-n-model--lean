module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Master
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformity of the unit-arm estimate. The shoulder estimate can
be applied to a geometric combination of row entropies. Each arm of
each constituent then contributes positively to the combined arm.
This tests an arbitrary proposed sequence of exceptional rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Arm Equator.Arm.Slot Equator.Arm.Slot.Step.Jump
open Equator.Shoulder (Allowance)
open Equator.Rim (G)
open Equator.Window.Pulse

variable (b : ℕ → Length.Band) {A X Y : Set ℂ}

theorem buffer (ha : Sweep.Window A) (hx : Sweep.Window X) (hy : Sweep.Window Y) :
    Reads b (fun S => Buffer.price S A X Y) :=
  ((sample b (ha.union hx)).sub (sample b hx)).add
    ((sample b (ha.union hy)).sub (sample b hy))

theorem charge_read (ha : Sweep.Window A) (hx : Sweep.Window X) (hy : Sweep.Window Y) :
    Reads b (fun S => charge S A X Y) := by
  simp_rw [charge_eq _ ha hx hy]
  exact (((sample b (ha.union hx)).add (sample b (hx.union hy))).sub (sample b hx)).sub
    (sample b ((ha.union hx).union hy))

theorem scale {F : Data → ℝ} (c : ℝ) (h : Reads b F) : Reads b (fun S => c * F S) := by
  unfold Reads at *
  simpa only [mul_left_comm c] using h.mul_left c

theorem straight (r w h : ℝ) : Reads b (fun S => G S r w h) :=
  buffer b (Flat.window_bar ..) (Flat.window_bottom ..)
    ((Flat.window_top ..).sdiff (Flat.window_bar ..))

variable {C d : ℝ} (hb : Sheet.Block) (ha : Amplitude) (a : Panels C d)

include hb ha a in
theorem power {α : ℝ} (hα : α < 1) : Equator.Rim.Rate.Power (G (blend b)) (1/8) α := by
  obtain ⟨t,K,ht,hK,h⟩ := large_power hb ha a le_rfl (by norm_num) hα
  refine ⟨t,K,ht,hK,fun r y hr hy hty => ?_⟩
  exact (straight b _ _ _).le (constant b _) fun n => h (b n) r y hr hy hty

include hb ha in
theorem allowance {α : ℝ} (hp : Equator.Rim.Rate.Power (G (blend b)) (1/8) α) :
    ∃ D : ℝ, 0 ≤ D ∧ Allowance (blend b) D := by
  obtain ⟨q₀,K,hq₀,hK,hp⟩ := hp
  let q := min q₀ (1/8000)
  have hq : 0 < q := lt_min hq₀ (by norm_num)
  have hu : q ≤ 1/8000 := min_le_right ..
  obtain ⟨D,hD,hd⟩ := wide hb ha hq hu
  have h0 := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (mul_nonneg hK (Real.rpow_nonneg hq.le α))
  refine ⟨D + 2*(K*q^α),add_nonneg hD h0,?_⟩
  intro s L W x y A X Y hs hA hX hY h
  have hr : 0 < Equator.Rim.ρ*s := by unfold Equator.Rim.ρ; exact mul_pos (by norm_num) h.pos
  have he := hp _ _ hr (mul_pos hq hr) (mul_le_mul_of_nonneg_right
    (show q ≤ q₀ from min_le_left ..) hr.le)
  rw [div_mul_eq_mul_div,one_mul,mul_div_cancel_right₀ _ hr.ne'] at he
  have hl : 1 ≤ L/s := (one_le_div h.pos).mpr hs
  let r := Equator.Rim.ρ*s
  have hh : charge (blend b) A X Y ≤ D*(L/s)^2 + 2*G (blend b) r (r/8) (q*r) := by
    exact (charge_read b hA hX hY).le
      ((constant b (D*(L/s)^2)).add (scale b 2 (straight b r (r/8) (q*r))))
      fun n => hd (b n) s L h.pos hs hA hX hY (h.slit hq hu)
  refine hh.trans ?_
  rw [add_mul D]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left he zero_le_two).trans
    (le_mul_of_one_le_right h0 (one_le_pow₀ hl))

include hb ha a in
theorem shoulders {α : ℝ} (hα : 0 < α) (hu : α < 1) :
    Equator.Shoulder.Estimate (blend b) .affine (α/4) ∧
    Equator.Shoulder.Estimate (blend b) .curved (α/32) := by
  have hp := power b hb ha a hu
  obtain ⟨D,hD,hd⟩ := allowance b hb ha hp
  have hs := laws b
  exact Equator.Shoulder.two_shoulders hs (monotone b) hs.translate (flip b) hd hD hα hu.le hp

include hb ha a in
theorem arm : ∃ K ≥ (0:ℝ), ∀ t : ℝ, Tube.arm (blend b) 1 t ≤ K := by
  have hh := shoulders b hb ha a (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  exact Equator.Contact.unit_of (laws b) (monotone b) (flip b) (by norm_num) hh.2

include hb ha a in
theorem uniform :
    ∃ K ≥ (0:ℝ), ∀ (β : Length.Band) (t : ℝ), Tube.arm (entropy β) 1 t ≤ K := by
  by_contra! hu
  choose b t ht using fun n : ℕ =>
    hu ((n:ℝ) / coeff n) (div_nonneg (Nat.cast_nonneg _) (coeff_pos n).le)
  obtain ⟨K,_,hk⟩ := arm b hb ha a
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have hl : coeff n * Tube.arm (entropy (b n)) 1 (t n) ≤ Tube.arm (blend b) 1 (t n) :=
    excess_le b n _ _ (mul_pos (Real.exp_pos _) one_pos).le
  exact hn.not_ge (((div_lt_iff₀' (coeff_pos n)).mp (ht n)).le.trans (hl.trans (hk (t n))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

theorem drift_input (ht : Current.BoundedTwist) : Drift.Input := by
  have hb := Sheet.block ht
  obtain ⟨C,d,a⟩ := Square.panels amplitude_bound hb
  exact ⟨⟨C,d,a⟩,amplitude_bound,hb,Rim.Series.uniform hb amplitude_bound a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
