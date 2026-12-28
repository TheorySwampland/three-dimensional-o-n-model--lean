module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Face
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform lattice sum for the common envelope, with no separation of panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {x y : Site} {r t m : ℕ} {p A : ℝ} {V : Finset Site}
variable {ν : ℝ} {S : Finset Site}

theorem edge_power (hr : 1 ≤ r) (hp : p ≤ 13/14) (x y : Site) (S : Finset Site) :
    edge r S x y ^ p ≤ proximity r x y ^ p + root r S x ^ 13 := by
  have hx := ratio_one hr S x
  have hy := proximity_pos r x y
  have hw := root_one hr S x
  rcases le_total (ratio r S x) (proximity r x y) with h|h
  · rw [edge,max_eq_right h]
    exact le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans hw) _)
  rw [edge,max_eq_left h,root_face hr]
  exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hx hp)

theorem split_cost (hr : 1 ≤ r) (h : 1/2 ≤ ν) (h' : ν < 3/4)
    (S : Finset Site) (x y : Site) :
    kernel ν r S x y ^ exponent ν ≤ proximity r x y ^ (2*ν+3/2) +
      root r S x ^ 13 * proximity r x y ^ (5/2:ℝ) +
      root r S y ^ 13 * proximity r x y ^ (5/2:ℝ) +
      root r S x ^ 13 * (root r S y ^ 13 * proximity r x y ^ (3/2:ℝ)) := by
  let q := (4*ν+3)/7
  let a := proximity r x y
  let X := root r S x ^ 13
  let Y := root r S y ^ 13
  have ha : 1 ≤ a := proximity_one ..
  have ha' := zero_lt_one.trans_le ha
  have hx : 0 ≤ X := pow_nonneg (zero_le_one.trans (root_one hr ..)) _
  have hy : 0 ≤ Y := pow_nonneg (zero_le_one.trans (root_one hr ..)) _
  have hq : q ≤ 13/14 := by unfold q; linarith only [h']
  have hx' := zero_le_one.trans (edge_one r S x y)
  have hy' := zero_le_one.trans (edge_one r S y x)
  have hd := edge_power hr hq y x S
  rw [proximity_symm r y x] at hd
  rw [kernel_power h,product,Real.mul_rpow hx' hy']
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (edge_power hr hq x y S) hd (Real.rpow_nonneg hy' _)
      (add_nonneg (Real.rpow_nonneg ha'.le _) hx))
    (Real.rpow_nonneg ha'.le (3/2*q))) ?_
  have hi : a^(3/2*q) * a^q * a^q = a^(2*ν+3/2) := by
    rw [← Real.rpow_add ha',← Real.rpow_add ha']
    congr 1
    unfold q
    ring
  have hj : a^(3/2*q) * a^q ≤ a^(5/2:ℝ) := by
    rw [← Real.rpow_add ha']
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith only [hq])
  have hk : a^(3/2*q) ≤ a^(3/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by linarith only [hq])
  change a^(3/2*q) * ((a^q + X) * (a^q + Y)) ≤ _
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add hi.le
    (mul_le_mul_of_nonneg_left hj hx)) (mul_le_mul_of_nonneg_left hj hy))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hy) hx))
  exact le_of_eq (by ring)

variable {R : Finset (Site × Site)} {k : ℕ} {c : Site}

def cost (ν : ℝ) (k : ℕ) :=
  8000 * pureCost (2*ν+3/2) +
  64 * density k * pureCost (5/2) + 64 * density k * pureCost (5/2) +
  64 * density k * faceCost k

theorem cost_pos (h : 1/2 ≤ ν) (h' : ν < 3/4) (k : ℕ) : 0 < cost ν k := by
  have ha := pureCost_pos (by linarith only [h] : 0 ≤ 2*ν+3/2) (by linarith only [h'])
  have hb := pureCost_pos (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)
  have hd := density_pos k
  have hf := faceCost_pos k
  unfold cost
  positivity

theorem weighted_sum (hr : 1 ≤ r) (hv : V ⊆ move c (box (7*r))) (hk : R.card ≤ k)
    {f : Site → Site → ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, ∑ y ∈ V, f x y ≤ A * (r:ℝ)^3) :
    ∑ x ∈ V, ∑ y ∈ V, root r (R.biUnion rect) x ^ 13 * f x y ≤
      64 * density k * A * (r:ℝ)^6 := by
  have hd : density R.card ≤ density k :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num))
  have ht := (face_total hr hv R).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 64)) (by positivity))
  simp_rw [← mul_sum]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x)
    (pow_nonneg (zero_le_one.trans (root_one hr ..)) _)).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ A * (r:ℝ)^3)).trans_eq (by ring)

/-- The exponent is strictly larger than one. The only critical
power in three dimensions is the one where both radii follow
the separation, namely 2ν+3/2. -/
theorem kernel_sum (hr : 1 ≤ r) (h : 1/2 ≤ ν) (h' : ν < 3/4)
    (hv : V ⊆ move c (box (7*r))) (hk : R.card ≤ k) :
    ∑ x ∈ V, ∑ y ∈ V, kernel ν r (R.biUnion rect) x y ^ exponent ν ≤
      cost ν k * (r:ℝ)^6 := by
  have ha : 0 ≤ 2*ν+3/2 := by linarith only [h]
  have hb : 2*ν+3/2 < 3 := by linarith only [h']
  have hc := pureCost_pos ha hb
  have h₁ : (∑ x ∈ V, ∑ y ∈ V, proximity r x y ^ (2*ν+3/2)) ≤
      8000 * pureCost (2*ν+3/2) * (r:ℝ)^6 := by
    refine (sum_le_sum fun x _ => pure_row hr hv x ha hb).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (total_bound hr hv) (by positivity)).trans_eq (by ring)
  have h₂ := weighted_sum hr hv hk
    (pureCost_pos (by norm_num : (0:ℝ) ≤ 5/2) (by norm_num)).le
    (f := fun x y => proximity r x y ^ (5/2:ℝ))
    (fun x => pure_row hr hv x (by norm_num) (by norm_num))
  have h₃ : (∑ x ∈ V, ∑ y ∈ V, root r (R.biUnion rect) y ^ 13 * proximity r x y ^ (5/2:ℝ)) ≤
      64 * density k * pureCost (5/2) * (r:ℝ)^6 := by
    rw [sum_comm]
    refine le_trans ?_ h₂
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [proximity_symm r y x])
  have hd : density R.card ≤ density k :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num))
  have he : faceCost R.card ≤ faceCost k :=
    mul_le_mul_of_nonneg_left hd (add_nonneg (by norm_num)
      (zero_le_one.trans (factor_one (by norm_num) (by norm_num))))
  have h₄ := weighted_sum hr hv hk (faceCost_pos k).le
    (f := fun x y => root r (R.biUnion rect) y ^ 13 * proximity r x y ^ (3/2:ℝ))
    (fun x => (face_row hr hv R x).trans (mul_le_mul_of_nonneg_right he (by positivity)))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    split_cost hr h h' (R.biUnion rect) x y).trans ?_
  simp only [sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by unfold cost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
