module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Continuous
import Mathlib.MeasureTheory.Integral.Prod

/-! In center and difference angles the residual system is the Gram kernel
of two independent layers with the same weakened couplings. In particular,
a squared center charge gives a square of an unnormalized coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} [Fintype E] (g : Graph I E)

/-- Folded Boltzmann weight with a real center insertion. -/
def density (r : I → ℝ) (p : XY.Charge I) (z : Sample I) : ℝ :=
  re (p z.1) * Real.exp (energy g z.1 (first r z) (second r z))

theorem continuous_density (r : I → ℝ) (p : XY.Charge I) : Continuous (density g r p) :=
  (continuous_re.comp ((map_continuous p).comp continuous_fst)).mul (continuous_energy g r).rexp

variable {r : I → ℝ}

/-- The two real coordinates of the difference angle give the two terms
in the dot product of a folded edge. -/
theorem energy_eq (z : Sample I) :
    energy g z.1 (first r z) (second r z) =
      ∑ e, 2 * g.coupling e * re (g.charge e z.1) *
        (r (g.left e) * r (g.right e) * re (g.charge e z.2)) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  change _ = 2 * g.coupling e * re (z.1 (g.left e) / z.1 (g.right e)) *
    (_ * re (z.2 (g.left e) / z.2 (g.right e)))
  rw [real_div (z.2 (g.left e))]
  unfold first second
  ring

private theorem energy_gram (h0 : 0 ≤ r) (u v : I → Circle) :
    let A := g.weaken (fun i => r i ^ 2)
    energy g u (first r (u, v)) (second r (u, v)) =
      ∑ k, feature g.charge A A 1 k u * feature g.charge A A 1 k v := by
  intro A
  rw [energy_eq g (u, v), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : g.weaken (fun i => r i ^ 2) e = g.coupling e * r (g.left e) * r (g.right e) := by
    simp only [Graph.weaken, Real.sqrt_sq (h0 _)]
  rw [feature_dot g.charge (g.weaken_nonneg _) (fun _ => le_rfl), he, Pi.one_apply,
    one_mul, mul_one, map_div, map_mul, real_div, real_mul]
  ring

variable [Fintype I]

/-- Fourier coefficient of a single layer, with both endpoints of each
bond multiplied by their residual radii. -/
def Z (r : I → ℝ) (q : XY.Charge I) : ℝ :=
  coefficient g.charge (g.weaken (fun i => r i ^ 2)) q

theorem Z_nonneg (r : I → ℝ) (q : XY.Charge I) : 0 ≤ Z g r q :=
  coefficient_nonneg g.charge (g.weaken_nonneg _) q

theorem pair_integrable (r : I → ℝ) (p q : XY.Charge I) :
    Integrable (fun z => density g r p z * re (q z.2)) (law I) :=
  ((continuous_density g r p).mul
    (continuous_re.comp ((map_continuous q).comp continuous_snd))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem pair_integral (h0 : 0 ≤ r) (p q : XY.Charge I) :
    (∫ z, density g r (p*q) z * re ((q/p) z.2) ∂law I) = Z g r p * Z g r q := by
  rw [law, integral_prod _ (pair_integrable g r (p*q) (q/p)), Z, Z,
    ← gram_entry g.charge (g.weaken_nonneg _), ReflectionKernel.integral]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  simp only [density, realTest, ContinuousMap.coe_mk, mul_one, one_mul, energy_gram g h0 u v]
  exact mul_right_comm _ _ _

theorem integral_density (h0 : 0 ≤ r) (q : XY.Charge I) :
    (∫ z, density g r (q ^ 2) z ∂law I) = Z g r q ^ 2 := by
  simpa only [div_self', sq, show ∀ x : I → Circle, re ((1 : XY.Charge I) x) = 1 from
    fun _ => by simp [re], mul_one] using pair_integral g h0 q q

/-- Insert a dipole in both angular factors. The two signs shift one
layer by opposite charges, with the other coefficient unchanged. -/
theorem integral_dipole (h0 : 0 ≤ r) (q d : XY.Charge I) :
    (∫ z, density g r (q ^ 2) z * re (d z.1) * re (d z.2) ∂law I) =
      ((Z g r (q*d) + Z g r (q/d)) / 2) * Z g r q := by
  have hp := pair_integral g h0 q (q*d)
  have hm := pair_integral g h0 (q/d) q
  rw [mul_div_cancel_left, ← mul_assoc, ← sq] at hp
  rw [div_div_cancel, div_mul_eq_mul_div, ← sq] at hm
  have he (z : Sample I) :
      density g r (q ^ 2) z * re (d z.1) * re (d z.2) =
        (density g r (q ^ 2 * d) z * re (d z.2) + density g r (q ^ 2 / d) z * re (d z.2)) / 2 := by
    unfold density
    change _ = (re ((q ^ 2) z.1 * d z.1) * _ * _ + re ((q ^ 2) z.1 / d z.1) * _ * _) / 2
    rw [real_mul, real_div]
    ring
  simp only [he]
  rw [integral_div, integral_add (pair_integrable g r _ d) (pair_integrable g r _ d), hp, hm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base
end
