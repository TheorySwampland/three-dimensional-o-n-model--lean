module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Definition

/-! Cancel the vacuum factors in the normalized opposite-layer integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

theorem wave_combined (β : ℝ) (g : GroupO N) (y : Square L) (s : Layer N L) :
    wave N L β (combined g y s) = wave N L β s :=
  wave_fixed β _ (Copy.combined_preserving g y) (Copy.kernel_combined β g y) s

theorem cancel (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (g : GroupO N) (y : Square L) (s t : Layer N L) :
    (Spectral.power N L β (half L r) (s,t)).re *
        (Spectral.power N L β (half L r) (s,combined g y t)).re =
      Shape.theta N L β r * (wave N L β s ^ 2 * (wave N L β t ^ 2 *
        integrand β r y g (s,t))) * Vacuum.lead N L β ^ (2 * half L r) := by
  have he (a c : ℝ) : Shape.theta N L β r *
        (a / Real.sqrt (Shape.theta N L β r) * (c / Real.sqrt (Shape.theta N L β r))) =
      a*c := by
    have hp := Shape.theta_pos N hβ hL hr
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne']
  rw [← P_eq, ← P_eq, wave_combined, integrand, U_apply, U_apply, Nat.mul_comm 2, pow_mul]
  have hh := he (P N L β (half L r) s t) (P N L β (half L r) s (combined g y t))
  linear_combination -(wave N L β s ^ 2 * wave N L β t ^ 2 *
    (Vacuum.lead N L β ^ half L r) ^ 2) * hh

theorem twist (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) (g : GroupO N) (y : Square L) :
    Spectral.twist β (Vacuum.lead N L β) (half L r) (combined g y) =
      (Shape.theta N L β r : ℂ) * (overlap (Stationary.law N L β) β r g y : ℂ) := by
  have hi : Integrable (integrand β r y g) (independent N L β) :=
    FixedCenter.Large.Charge.integrable_of_continuous _
      ((continuous_integrand N β r y).uncurry_left g)
  have hv := Vacuum.lead_pos N L β
  rw [Spectral.twist, div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hv.ne')),
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    overlap, integral_prod _ hi, integral_law_real, ← integral_const_mul,
    ← integral_mul_const, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [integral_law_real, ← integral_const_mul, ← integral_const_mul,
    ← integral_mul_const, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← cancel hβ hL hr g y s t, Complex.ofReal_mul, power_real, power_real]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
