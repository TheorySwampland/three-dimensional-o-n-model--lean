module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Rect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trace of the narrow perturbation carries one factor of its
distance from the edge. Interpolating this factor against the
strip width yields two distinct powers for mass and energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip

open Critical MeasureTheory Set Real Filter
open Critical.Rotation (Plane)
open scoped ENNReal

variable {Δ d r s A k a b : ℝ} {ψ : Plane → ℝ}

def den (p : Plane) := 1 + ‖p‖^2/4

theorem den_ge (p : Plane) : 1 ≤ den p := by unfold den; linarith only [sq_nonneg ‖p‖]

theorem den_pos (p : Plane) : 0 < den p := zero_lt_one.trans_le (den_ge p)

theorem coordinate (p : Plane) (i : Fin 2) (ha : 0 ≤ a) :
    den p ^ (-(a/2)) ≤ (4:ℝ)^(a/2) * (max 1 |p i|)^(-a) := by
  have hp := den_pos p
  have hm : 0 < max 1 |p i| := zero_lt_one.trans_le (le_max_left _ _)
  have hh : (max 1 |p i|)^2 ≤ 4*den p := by
    have hi : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
    rcases le_total 1 |p i| with h|h
    · rw [max_eq_right h]
      unfold den
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hi 2]
    rw [max_eq_left h,one_pow]
    linarith only [den_ge p]
  have hu := rpow_le_rpow_of_nonpos (sq_pos_of_pos hm) hh (neg_nonpos.mpr (div_nonneg ha zero_le_two))
  rw [← rpow_natCast_mul hm.le,Nat.cast_ofNat,show 2 * -(a/2) = -a by ring,
    mul_rpow (by norm_num) hp.le,rpow_neg (by norm_num : (0:ℝ) ≤ 4)] at hu
  exact (inv_mul_le_iff₀ (by positivity : 0 < (4:ℝ)^(a/2))).mp hu

/-- A bound on one ray, including the angular Jacobian. -/
structure Fits (d A s : ℝ) (ψ : Plane → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ ψ p
  bound : ∀ p, ψ p ≤ A * |p 1| * den p ^ (-d)
  narrow : ∀ p, ψ p ≠ 0 → |p 1| ≤ s * den p

theorem Fits.weight (h : Fits d A s ψ) (w : ℝ) :
    Fits (d+w) A s (fun p => ψ p * den p^(-w)) where
  nonneg p := mul_nonneg (h.nonneg _) (rpow_nonneg (den_pos _).le _)
  bound p := by
    rw [neg_add,rpow_add (den_pos p),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.bound _) (rpow_nonneg (den_pos _).le _)
  narrow p hp := h.narrow p (left_ne_zero_of_mul hp)

theorem Fits.interpolate (h : Fits d A s ψ) (hA : 0 ≤ A) (hs : 0 < s)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : k+a/2+b/2 ≤ d) (p : Plane) :
    ψ p ≤ A * s^k * ((4:ℝ)^(a/2)*4^(b/2)) * rect 0 a (k-1) b p := by
  by_cases hz : ψ p = 0
  · rw [hz]
    exact mul_nonneg (by positivity) (rect_nonneg ..)
  have hp := den_pos p
  have hx : 0 < |p 1| := by
    by_contra! hle
    have hu := h.bound p
    rw [le_antisymm hle (abs_nonneg _),mul_zero,zero_mul] at hu
    exact hz (le_antisymm hu (h.nonneg p))
  have hv : |p 1| ≤ s^k * den p^k * |p 1|^(-(k-1)) := by
    rw [← mul_rpow hs.le hp.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rpow_le_rpow hx.le
      (h.narrow p hz) hk.le) (by positivity))
    rw [← rpow_add hx,show k + -(k-1) = 1 by ring,rpow_one]
  have hw : den p^k * den p^(-d) ≤
      (4:ℝ)^(a/2) * (max 1 |p 0|)^(-a) * (4^(b/2) * (max 1 |p 1|)^(-b)) := by
    refine le_trans ?_ (mul_le_mul (coordinate p 0 ha) (coordinate p 1 hb)
      (rpow_nonneg hp.le _) (by positivity))
    rw [← rpow_add hp,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (den_ge _) (by linarith only [hh])
  calc ψ p ≤ A * (s^k * den p^k * |p 1|^(-(k-1))) * den p^(-d) :=
          (h.bound p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA)
            (rpow_nonneg hp.le _))
    _ = (A*s^k*|p 1|^(-(k-1))) * (den p^k * den p^(-d)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity :
        0 ≤ A*s^k*|p 1|^(-(k-1)))).trans_eq (by
      rw [rect,profile,profile,neg_zero,rpow_zero]
      ring)

def massOrder : ℝ := 2 - 1/10000
def normOrder (Δ : ℝ) := 5/2 - Δ - 1/10000
def massModel := rect 0 (3/2) (massOrder-1) (1/2)
def normModel (Δ : ℝ) := rect 0 (3/4) (normOrder Δ-1) (1/4)

theorem mass_integrable : Integrable massModel := by
  apply integrable_rect <;> norm_num [massOrder]

theorem norm_finite (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) :
    flat (2*Δ) (normModel Δ) < ∞ := by
  rw [show 2*Δ = (1-1/10000) + (2*Δ-1+1/10000) by ring]
  apply flat_rect
  · constructor <;> norm_num
  · constructor <;> linarith only [hΔ.1,hΔ.2]
  · norm_num
  · norm_num
  · unfold normOrder; linarith only
  · unfold normOrder; linarith only

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip
end
