module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Critical
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three growth factors restore the full doubled volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

theorem volume (d a b u v T p : ℝ) :
    4*(v-b)*(T*(2*d+2*a)*p) + 4*(u-b)*(T*(2*a)*p) + 4*(u-b)*(T*(2*d)*p) +
      2*(T*(2*d+2*a)*(4*b)*p) = 2*(T*(2*d+2*a)*(2*u+2*v)*p) := by
  ring

theorem ratio {d a b u v : ℕ} {T p δ η x y z P Q : ℝ}
    (hu : b ≤ u) (hv : b ≤ v) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hP : 0 < P) (hQ : 0 < Q)
    (hx' : Real.log x ≤ T*(2*(d:ℝ)+2*(a:ℝ))*p+δ)
    (hy' : Real.log y ≤ T*(2*(a:ℝ))*p+δ)
    (hz' : Real.log z ≤ T*(2*(d:ℝ))*p+δ)
    (hP' : Real.log P ≤ T*(2*(d:ℝ)+2*(a:ℝ))*(4*(b:ℝ))*p+η)
    (hQ' : T*(2*(d:ℝ)+2*(a:ℝ))*(2*(u:ℝ)+2*(v:ℝ))*p-η ≤ Real.log Q) :
    (x^4)^(v-b) * (y^4)^(u-b) * (z^4)^(u-b) * P^2 ≤
      Q^2 * Real.exp (4*((v-b : ℕ):ℝ)*δ + 8*((u-b : ℕ):ℝ)*δ + 4*η) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  calc
    _ ≤ ((v-b : ℕ):ℝ)*(4*(T*(2*(d:ℝ)+2*(a:ℝ))*p+δ)) +
        ((u-b : ℕ):ℝ)*(4*(T*(2*(a:ℝ))*p+δ)) +
        ((u-b : ℕ):ℝ)*(4*(T*(2*(d:ℝ))*p+δ)) +
        2*(T*(2*(d:ℝ)+2*(a:ℝ))*(4*(b:ℝ))*p+η) := by
      gcongr
    _ = 2*(T*(2*(d:ℝ)+2*(a:ℝ))*(2*(u:ℝ)+2*(v:ℝ))*p-η) +
        (4*((v-b : ℕ):ℝ)*δ + 8*((u-b : ℕ):ℝ)*δ + 4*η) := by
      rw [Nat.cast_sub hu, Nat.cast_sub hv]
      ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
