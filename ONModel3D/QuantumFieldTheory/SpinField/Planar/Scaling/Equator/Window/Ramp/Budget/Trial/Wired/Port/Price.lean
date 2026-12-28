module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Connect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-point instance of the two-row connection estimate
bounds any extra leg through the exterior root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (response response_nonneg response_self response_comm)
open Thermal.Exclusion.Wall.Response.Vector (level_eq)
open Thermal.Length.Weak (weight_eq)
open Thermal.Dose.Transport (magnet)
open Current.Twist.Row.Jump (tile_size)
open Plan.Scale (Growth State leg leg_pos)

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (g : NonGaussian.Bridge.Graph V E)

theorem passage (x o y : V) :
    response g 1 x o * response g 1 o y ≤ 16 * response g 1 x y := by
  have he : response g 1 o o = 1 := response_self g zero_le_one o
  have hp := Thermal.Length.Arrival.response_connect g (q := 1) one_pos one_pos {o}
    (fun _ _ => rfl) (by simpa only [mem_singleton,forall_eq] using he.ge)
    (by simpa only [mem_singleton,forall_eq,sum_singleton] using he.le) x y
  rw [response_comm g 1 o y]
  simpa only [sum_singleton,one_mul,one_pow,mul_one] using hp

variable {A B K m : ℝ}

theorem attach (T : Finset I) (P : I → V) (x o : V)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {e c : ℝ}
    (hweak : m ≤ e + response g 1 x o * c)
    (he : e * A ≤ K * ∑ z ∈ T, response g 1 x (P z))
    (hc : c * A ≤ B * ∑ z ∈ T, response g 1 o (P z)) :
    m * A ≤ (K + 16 * B) * ∑ z ∈ T, response g 1 x (P z) := by
  refine (mul_le_mul_of_nonneg_right hweak hA).trans ?_
  rw [add_mul,mul_assoc,add_mul]
  refine add_le_add he ((mul_le_mul_of_nonneg_left hc (response_nonneg ..)).trans ?_)
  rw [mul_left_comm, mul_comm 16, mul_assoc B 16]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun _ _ => passage g _ _ _

variable {ν : State} {α C R : ℝ} {s : ℕ}

theorem normalize (a : Growth ν α C) (hs : 1 ≤ s) (hm : 0 ≤ m)
    (he : m * Thermal.Length.Wire.weight betaChi s ≤ K * R) :
    m ≤ (343 * Real.sqrt C * K) / leg ν s * (R / (box (3*s)).card) := by
  have hc := a.constant_pos
  have hl := leg_pos a.free s
  have hp : leg ν s ≤ Real.sqrt C * magnet ν s := by
    rw [magnet,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (a.density s hs).1
  rw [weight_eq ⟨betaChi_pos,le_rfl⟩ hs,level_eq a.free] at he
  have hn : 0 < ((box (3*s)).card:ℝ) :=
    (pow_pos (Nat.cast_pos.mpr hs) 3).trans_le (tile_size hs).1
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hl hn)]
  calc
    _ ≤ m * ((Real.sqrt C * magnet ν s) * (343 * (s:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp (tile_size hs).2 hn.le (hl.le.trans hp)) hm
    _ = 343 * Real.sqrt C * (m * ((s:ℝ)^3 * magnet ν s)) := by ring
    _ ≤ 343 * Real.sqrt C * (K * R) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
