module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An arbitrary finite subset of the time-zero plane has the same
endpoint-weight estimate as a single face. No decomposition of the
record into rectangles is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Radial (abs_le_rad)
open Equator.Window.Bridge Equator.Window.Bridge.Overlap
open Equator.Arm.Opening.Guard (Flat)

variable {r t : ℕ} {J V : Finset Site} {x c : Site} {ν : ℝ}

private theorem flat_face (hr : 1 ≤ r) (hJ : Flat J) (x : Site) :
    root r J x ^ 13 ≤ 1 + face r x 0 0 := by
  have hface := face_nonneg hr x 0 0
  by_cases hx : x ∈ J
  · rw [root_face hr,ratio,ite_eq_left hx,Real.one_rpow]
    exact le_add_of_nonneg_right hface
  have hm : radius r J x ∈ distances r J x := min'_mem _ _
  rcases mem_insert.mp hm with h|h
  · have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    rw [root_face hr,ratio,ite_eq_right hx,h,max_eq_right hr',
      div_self (zero_lt_one.trans_le hr').ne',Real.one_rpow]
    exact le_add_of_nonneg_right hface
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  have hd := abs_le_rad (x-y) 0
  rw [Pi.sub_apply,Int.cast_sub,hJ y hy,he] at hd
  exact (face_le hr hx hd).trans (le_add_of_nonneg_left zero_le_one)

private theorem weight_sum (hr : 1 ≤ r) (hJ : Flat J) (hV : V ⊆ move c (box (2*r))) :
    ∑ x ∈ V, root r J x ^ 13 ≤ 875 * (r:ℝ)^3 := by
  refine (sum_le_sum fun x _ => flat_face hr hJ x).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add (site_count hr hV) (face_sum hr hV 0 0)).trans_eq (by ring)

private theorem weight_ball (ht : 1 ≤ t) (htr : t ≤ r) (hJ : Flat J) (x : Site) :
    ∑ y ∈ near x t V, root r J y ^ 13 ≤ 875 * (r:ℝ) * (t:ℝ)^2 := by
  refine (sum_le_sum fun y _ => face_scale ht htr J y).trans ?_
  rw [← mul_sum]
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine (mul_le_mul_of_nonneg_left (weight_sum ht hJ (near_subset x t V))
    (div_nonneg (Nat.cast_nonneg _) ht'.le)).trans_eq ?_
  field_simp

private theorem weight_total (hr : 1 ≤ r) (hJ : Flat J) (hV : V ⊆ move c (box (7*r))) :
    ∑ x ∈ V, root r J x ^ 13 ≤ 56000 * (r:ℝ)^3 := by
  have hle : r ≤ 4*r := by omega
  refine (sum_le_sum fun x _ => ?_).trans ((weight_sum (hr.trans hle) hJ (cover hV)).trans_eq ?_)
  · rw [root_face hr,root_face (hr.trans hle)]
    exact Real.rpow_le_rpow (zero_le_one.trans (ratio_one hr J x))
      (ratio_mono hr hle J x) (by norm_num)
  push_cast
  ring

private theorem weight_row (hr : 1 ≤ r) (hJ : Flat J) (hV : V ⊆ move c (box (7*r))) (x : Site) :
    ∑ y ∈ V, root r J y ^ 13 * proximity r x y ^ (3/2:ℝ) ≤
      (56000+875*factor 2 (3/2)) * (r:ℝ)^3 := by
  have h := row_sum (m := 2) (V := V) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
    (by positivity : 0 ≤ 875*(r:ℝ))
    (fun y => pow_nonneg (zero_le_one.trans (root_one hr J y)) 13)
    (fun _ ht htr => weight_ball ht htr hJ x) hr
  exact (h.trans (add_le_add (weight_total hr hJ hV) le_rfl)).trans_eq (by ring)

private theorem weighted {F : Site → Site → ℝ} {A : ℝ} (hr : 1 ≤ r) (hJ : Flat J)
    (hV : V ⊆ move c (box (7*r))) (hA : 0 ≤ A)
    (hF : ∀ x, ∑ y ∈ V, F x y ≤ A*(r:ℝ)^3) :
    ∑ x ∈ V, ∑ y ∈ V, root r J x ^ 13 * F x y ≤ 56000*A*(r:ℝ)^6 := by
  simp only [← mul_sum]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hF x)
    (pow_nonneg (zero_le_one.trans (root_one hr J x)) 13)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (weight_total hr hJ hV) (by positivity)).trans_eq (by ring)

def planeCost (ν : ℝ) :=
  8000*pureCost (2*ν+3/2) + 56000*pureCost (5/2) + 56000*pureCost (5/2) +
    56000*(56000+875*factor 2 (3/2))

theorem planeCost_pos (hl : 1/2 ≤ ν) (hu : ν < 3/4) : 0 < planeCost ν := by
  have hp := pureCost_pos (by linarith only [hl] : 0 ≤ 2*ν+3/2) (by linarith only [hu])
  have hq := pureCost_pos (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)
  have hf : 0 < factor 2 (3/2) := zero_lt_one.trans_le
    (factor_one (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num))
  unfold planeCost
  positivity

theorem kernel_sum_flat (hr : 1 ≤ r) (hl : 1/2 ≤ ν) (hu : ν < 3/4)
    (hJ : Flat J) (hV : V ⊆ move c (box (7*r))) :
    ∑ x ∈ V, ∑ y ∈ V, kernel ν r J x y ^ exponent ν ≤ planeCost ν * (r:ℝ)^6 := by
  have hp : 0 ≤ 2*ν+3/2 := by linarith only [hl]
  have hp' : 2*ν+3/2 < 3 := by linarith only [hu]
  have h₁ : (∑ x ∈ V, ∑ y ∈ V, proximity r x y ^ (2*ν+3/2)) ≤
      8000*pureCost (2*ν+3/2)*(r:ℝ)^6 := by
    refine (sum_le_sum fun x _ => pure_row hr hV x hp hp').trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (total_bound hr hV)
      (by have := pureCost_pos hp hp'; positivity)).trans_eq (by ring)
  have h₂ := weighted hr hJ hV
    (pureCost_pos (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)).le
    (fun x => pure_row hr hV x (by norm_num) (by norm_num))
  have h₃ : (∑ x ∈ V, ∑ y ∈ V, root r J y ^ 13 * proximity r x y ^ (5/2:ℝ)) ≤
      56000*pureCost (5/2)*(r:ℝ)^6 := by
    rw [sum_comm]
    refine le_trans ?_ h₂
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [proximity_symm r y x])
  have hA : 0 ≤ 56000+875*factor 2 (3/2) := by
    have hf := factor_one (m := 2) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
    linarith only [hf]
  have h₄ := weighted hr hJ hV hA (fun x => weight_row hr hJ hV x)
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => split_cost hr hl hu J x y).trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by unfold planeCost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Touch
end
