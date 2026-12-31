module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Distances to the two contacts give inner and outer bounds in the inverted chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

namespace Lens

theorem norm_fan (hpa : dist p a = r) (hn : p ≠ q) (hz : z ≠ p) :
    ‖fan a p q z‖ = r * (dist z q / (dist z p * dist q p)) := by
  have h {x : ℂ} (he : x ≠ p) : conj (x-p) ≠ 0 := by
    simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr he
  rw [fan,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_conj,
    ← dist_eq_norm,hpa,← dist_eq_norm,Corner.flip,Corner.flip,dist_inv_inv₀ (h hz) (h hn.symm),
    Complex.dist_conj_conj,Complex.norm_conj,Complex.norm_conj,
    dist_sub_right,← dist_eq_norm,← dist_eq_norm]

private theorem upper_bound {u : ℝ} (hu : 0 ≤ u) (h₁ : u ≤ dist z p) (h₂ : u ≤ dist q p) :
    u * dist z q ≤ 2 * (dist z p * dist q p) := by
  rw [dist_comm q p] at h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ dist p q from dist_nonneg),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ dist z p from dist_nonneg),
    mul_le_mul_of_nonneg_left (dist_triangle z p q) hu]

theorem annulus (hpa : dist p a = r) (hqa : dist q a = r)
    (hc : 0 < c) (hr : r ∈ Icc c C) {u : ℝ} (hu : 0 < u)
    (hz : u ≤ dist z p) (hq : u ≤ dist z q) (hp : u ≤ dist q p) :
    c*u/(8*C^2) ≤ ‖fan a p q z‖ ∧ ‖fan a p q z‖ ≤ 2*C/u := by
  have hp' := hu.trans_le hp
  have hz' := hu.trans_le hz
  have hC := hc.trans_le (hr.1.trans hr.2)
  have hm : dist q p ≤ 2*C := by
    linarith only [dist_triangle q a p,dist_comm p a,hpa,hqa,hr.2]
  rw [norm_fan hpa (dist_pos.mp hp').symm (dist_pos.mp hz'),← mul_div_assoc]
  constructor
  · have he := upper_bound hu.le hq (hp.trans_eq (dist_comm q p))
    rw [dist_comm p q] at he
    have hi : u*(dist z p * dist q p) ≤ 8*C^2 * dist z q := by
      linarith only [mul_le_mul_of_nonneg_right he hp'.le,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le hm 2)
          (show 0 ≤ dist z q from dist_nonneg)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = c*(u*(dist z p * dist q p)) := by ring
      _ ≤ r*(8*C^2 * dist z q) := mul_le_mul hr.1 hi (by positivity) (hc.trans_le hr.1).le
      _ = _ := by ring
  have he := upper_bound hu.le hz hp
  rw [div_le_div_iff₀ (by positivity) hu]
  linarith only [mul_le_mul hr.2 he (by positivity) hC.le]

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
