module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalizing a window in the white panel by the actual outer box
sum cancels the terminal magnetic logarithm. The comparison applies to
arbitrary real window levels before choosing a center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open NonGaussian Threshold Qualification

/-- The upper endpoint of the precision interval per lattice site. -/
def whitePrice (ν : State) (α : ℝ) (R r : ℕ) :=
  ((R:ℝ)/r)^(epsilon α) * precision α ν R r / boxSum ν R

variable {ν : State} {α C N : ℝ} {r R : ℕ}

theorem outer_eq (hr : 1 ≤ r) (he : (R:ℝ)/r = N) : (R:ℝ) = (r:ℝ) * N := by
  rw [← he,mul_div_cancel₀ _ (Nat.cast_pos.mpr hr).ne']

theorem outer_pos (hr : 1 ≤ r) (he : (R:ℝ)/r = N) (hn : 1 ≤ N) : 1 ≤ R := by
  have hh := (one_le_div (Nat.cast_pos.mpr hr : 0 < (r:ℝ))).mp (hn.trans_eq he.symm)
  exact hr.trans (Nat.cast_le.mp hh)

theorem density_pos (hν : IsFreeBoundaryState betaChi ν) (α : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    0 < whitePrice ν α R r :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr hr)) _)
    (precision_pos hν α hr hR)) (boxSum_pos hν _)

namespace Growth

variable (a : Growth ν α C)
include a

theorem magnetic_upper (hr : 1 ≤ r) (hR : r ≤ R) :
    axial ν r / axial ν R ≤ C^2 * ((R:ℝ)/r)^(3/2-2*α) := by
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have ht := div_pos hy hx
  have he := a.gain r R hr hR
  rw [relative_ratio,← mul_div_assoc,le_div_iff₀
    (div_pos (axial_pos a.free _) (axial_pos a.free _))] at he
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht α)
  refine he.trans ((mul_le_mul_of_nonneg_left (a.harmonic r R hr hR)
    a.constant_pos.le).trans_eq ?_)
  rw [mul_left_comm _ (C^2),← Real.rpow_add ht,show α+(3/2-2*α) = 3/2-α by ring]
  ring

theorem volume_ratio (hr : 1 ≤ r) (he : (R:ℝ)/r = N) (hn : 1 < N) (x y : ℝ) :
    ((r:ℝ)*N^x)^3 * axial ν (radius r N y) ≤ C * boxSum ν R *
      N^(3*x - 3 + (Q ν r N 1 - Q ν r N y)) := by
  have ht := zero_lt_one.trans hn
  have ha := axial_pos a.free R
  have hl : radius r N 1 = R := by rw [← he,radius_one hr]
  have hq : N^(3*x - 3) = (N^x)^3 / N^3 := by
    rw [Real.rpow_sub ht,Real.rpow_ofNat,← Real.rpow_mul_natCast ht.le]
    push_cast
    rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (a.volume (outer_pos hr he hn.le)).1 (Real.rpow_nonneg ht.le _))
  rw [Real.rpow_add ht,hq,Q_power a.free hn,hl,outer_eq hr he]
  exact le_of_eq (by field_simp)

theorem density_bound (hr : 1 ≤ r) (he : (R:ℝ)/r = N) (hn : 1 < N) (x y : ℝ) :
    whitePrice ν α R r * (((r:ℝ)*N^x)^3 * axial ν (radius r N y)) ≤
      C * N^(d α (D ν r N) - 3 + 2*epsilon α + 3*x - Q ν r N y) := by
  have ht := zero_lt_one.trans hn
  have hx := boxSum_pos a.free R
  have hq := precision_eq a.free α hr (he.symm ▸ hn : 1 < (R:ℝ)/r)
  rw [he] at hq
  rw [whitePrice,he,hq]
  refine (mul_le_mul_of_nonneg_left (a.volume_ratio hr he hn x y)
    (by positivity : 0 ≤ N^(epsilon α) * N^(m α (Q ν r N) (D ν r N)) / boxSum ν R)).trans_eq ?_
  rw [← Real.rpow_add ht,div_mul_eq_mul_div,div_eq_iff hx.ne']
  rw [mul_left_comm,← Real.rpow_add ht]
  unfold m
  ring_nf

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
