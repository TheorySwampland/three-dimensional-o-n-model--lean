module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Taylor

/-! # Analytic approximation of signed time samples -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

/-- A disk bound on an analytic approximation gives the signed estimate with a geometric tail. -/
theorem signed_analytic_bound (odd : Bool) (m : ℕ) (f : ℤ → ℂ) (g : ℂ → ℂ) (c : ℂ)
    {B R q δ : ℝ} (hR : 0 < R) (hd : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ B)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1/2) (hc : (100*m : ℝ)*‖c‖ ≤ q*R)
    (hδ : ∀ j : ℤ, j.natAbs ≤ 100*m → ‖f j - g (c*(j : ℂ))‖ ≤ δ) :
    ‖signed odd m f‖ ≤ 8*(mass+1)*Real.exp (309*m)*(δ+2*B*q^(100*m+1)) := by
  obtain ⟨P, hdeg, hP⟩ := analytic_polynomial hR hd hb hq₀ hq (100*m)
  refine signed_bound odd m f P hdeg c fun j hj => ?_
  have hz : ‖c*(j : ℂ)‖ ≤ q*R := by
    rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (norm_nonneg c)).trans hc
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g (c*(j : ℂ))) _).trans
    (add_le_add (hδ j hj) (hP _ hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
