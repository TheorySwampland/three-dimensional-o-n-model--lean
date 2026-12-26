module

public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Density

/-! The mass outside a finite set of modes appears as a scalar in the unnormalized limiting integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture

open MeasureTheory Filter Real
open Mehler (Label)
open Shape (coefficient theta d B widths)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {r R M : ℕ} {ρ β A : ℝ} {S : Finset Label}

open FixedCenter.Four
open Truncation (Space)
open scoped ENNReal

theorem field_product (hr : 0 < r) (hR : 0 < R) (v : Ratio.Block N S) :
    Ratio.field r v * Ratio.field R v = Truncation.cross N S r R * block r R v := by
  rw [Truncation.cross, Ratio.mixed, ← Finset.prod_coe_sort S (Ratio.mass N r R),
    block, Ratio.field, Ratio.field, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Ratio.mass_eq N hr hR]
  exact Mehler.geometric (Mehler.half_mem hr _) (Mehler.half_mem hR _) _

theorem amplitudes (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (p : Space N S) :
    Truncation.amplitude ρ r p * Truncation.amplitude ρ R p =
      (ZeroMode.mass N r R * Truncation.cross N S r R) * density ρ r R p := by
  rw [Truncation.amplitude, Truncation.amplitude, Truncation.tensor, Truncation.tensor,
    mul_mul_mul_comm, field_product hr hR, ZeroMode.geometric hρ hr hR, density, radial,
    mul_mul_mul_comm]

theorem normalized (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (hM : r + R = 2*M)
    (f : Space N S → ℝ) :
    Truncation.tail N S r R *
        (∫ p, f p * (Truncation.amplitude ρ r p * Truncation.amplitude ρ R p)
          ∂Truncation.reference N S) =
      (ZeroMode.mass N r R * exp (d N * (B M - (B r + B R) / 2))) *
        ∫ p, f p ∂model N S ρ r R := by
  have hp := (Truncation.tail_bound N S hr hR hM).1
  have he (p : Space N S) : f p * (Truncation.amplitude ρ r p * Truncation.amplitude ρ R p) =
      (ZeroMode.mass N r R * Truncation.cross N S r R) * (f p * density ρ r R p) := by
    rw [amplitudes hρ hr hR, mul_left_comm]
  simp_rw [he]
  rw [integral_const_mul, density_integral S hρ hr hR f, Truncation.tail,
    show (r + R)/2 = M by omega]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mixture
end
