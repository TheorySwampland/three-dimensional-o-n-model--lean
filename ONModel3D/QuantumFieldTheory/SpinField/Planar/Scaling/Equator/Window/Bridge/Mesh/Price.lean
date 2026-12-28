module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one high odd power for all three clock estimates.
The required power depends on the requested accuracy, while
the placement and the sampling law stay fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open Filter
variable {N C G A Y X η : ℝ} {k m : ℕ}

theorem order (hη : 0 < η) (k : ℕ) :
    ∃ m : ℕ, Odd m ∧ 24 < m ∧ (k:ℝ)+8 ≤ η/2 * m := by
  obtain ⟨j,hj⟩ := exists_nat_gt (((k:ℝ)+8)/(η/2))
  let m := 2*(j+12)+1
  have h : j ≤ m := by unfold m; omega
  exact ⟨m,⟨j+12,rfl⟩,by unfold m; omega,
    (div_le_iff₀' (half_pos hη)).mp (hj.le.trans (Nat.cast_le.mpr h))⟩

theorem charge (hm : (k:ℝ)+8 ≤ η/2 * m) (hN : 1 ≤ N) (hc : 3*C ≤ N)
    (hC : 0 ≤ C) (hg : 0 ≤ G) (hx' : X ≤ N^4)
    (ha : 0 < A) (hy : 0 ≤ Y) (hr : N^(η/2)*Y ≤ A) :
    X * (C * N^3 * G) * Y^m / A^m ≤ (1 / N^k * G) / 3 := by
  have hn := zero_lt_one.trans_le hN
  have hp : N^k * N^4 * N * N^3 * Y^m ≤ A^m := by
    calc
      _ = N^((k:ℝ)+8) * Y^m := by
        rw [Real.rpow_add hn,Real.rpow_natCast,Real.rpow_ofNat]
        ring
      _ ≤ N^(η/2 * m) * Y^m := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN hm) (by positivity)
      _ ≤ A^m := by
        rw [Real.rpow_mul_natCast hn.le,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hr _
  have hb : X * (3*C) ≤ N^4 * N := mul_le_mul hx' hc (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num),div_mul_eq_mul_div,one_mul,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = (N^k * (X * (3*C)) * N^3 * Y^m) * G := by ring
    _ ≤ (N^k * (N^4 * N) * N^3 * Y^m) * G := by gcongr
    _ ≤ _ := by rw [← mul_assoc (N^k),mul_comm G]; exact mul_le_mul_of_nonneg_right hp hg

theorem strip_price (hN : 1 ≤ N) (h₂ : 2 ≤ N^(η/4))
    (hx : X ≤ N^(η/4)) (hu : 0 ≤ Y) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ N^(-(2*η))) :
    N^(η/2) * (X * (q * Y)) ≤ Y / N^η / 2 := by
  have hn := zero_lt_one.trans_le hN
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),le_div_iff₀' (by positivity)]
  calc
    _ ≤ N^η * (2 * (N^(η/2) * (N^(η/4) * (q*Y)))) := by gcongr
    _ ≤ N^η * (N^(η/4) * (N^(η/2) * (N^(η/4) * (N^(-(2*η))*Y)))) := by gcongr
    _ = Y := by
      rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← Real.rpow_add hn,
        ← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_add hn]
      rw [show η+η/4+η/2+η/4 + -(2*η) = 0 by ring,Real.rpow_zero,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
