module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Pair
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
import Mathlib.MeasureTheory.Group.Integral

/-! Averaging over a common quarter turn of the difference angles replaces
the two sine insertions by a cosine of the difference. Ginibre comparison
then gives the two-point bound without dividing by a charged coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} [Fintype E] (g : Graph I E)

private def quarter : Circle :=
  ⟨Complex.I, by change Complex.I ∈ Metric.sphere (0 : ℂ) 1; simp⟩

private def turn (I : Type) : Sample I := (1, fun _ => quarter)

private theorem turn_fst (z : Sample I) : (turn I * z).1 = z.1 := one_mul _

private theorem turn_second (r : I → ℝ) (z : Sample I) (i : I) :
    second r (turn I * z) i = first r z i := by
  change r i * (Complex.I * (z.2 i : ℂ)).im = r i * (z.2 i : ℂ).re
  simp [Complex.mul_im]

private theorem turn_density (r : I → ℝ) (p : XY.Charge I) (z : Sample I) :
    density g r p (turn I * z) = density g r p z := by
  have he (e) : g.charge e (turn I * z).2 = g.charge e z.2 :=
    mul_div_mul_left_eq_div (z.2 (g.left e)) (z.2 (g.right e)) quarter
  simp only [density, energy_eq]
  simp only [turn_fst, he]

def entry (r : I → ℝ) (p : XY.Charge I) (i j : I) (z : Sample I) : ℝ :=
  density g r p z * signal z.1 (second r z) i j

theorem continuous_entry (r : I → ℝ) (p : XY.Charge I) (i j : I) :
    Continuous (entry g r p i j) :=
  (continuous_density g r p).mul
    ((continuous_apply j).comp ((continuous_apply i).comp (continuous_signal r)))

variable [Fintype I] {r : I → ℝ}

/-- The angular average of the two sine insertions is a real dipole in
each of the center and difference variables. -/
theorem integral_entry (h0 : 0 ≤ r) (q : XY.Charge I) (i j : I) :
    let d := evaluation i / evaluation j
    (∫ z, entry g r (q ^ 2) i j z ∂law I) =
      r i * r j * (((Z g r (q*d) + Z g r (q/d)) / 2) * Z g r q) := by
  intro d
  let f := entry g r (q ^ 2) i j
  have hc : Continuous f := continuous_entry g _ _ _ _
  have hi : Integrable f (law I) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : Integrable (fun z => f (turn I * z)) (law I) :=
    (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (z : Sample I) : f z + f (turn I * z) =
      2 * (r i * r j) * (density g r (q ^ 2) z * re (d z.1) * re (d z.2)) := by
    simp only [f, entry, signal, turn_density, turn_fst, turn_second]
    change _ = 2 * (r i * r j) *
      (density g r (q ^ 2) z * re (z.1 i / z.1 j) * re (z.2 i / z.2 j))
    rw [real_div (z.2 i)]
    unfold first second
    ring
  have h := integral_add hi ht
  have hr : (∫ z, f (turn I * z) ∂law I) = ∫ z, f z ∂law I :=
    integral_mul_left_eq_self (μ := (product I).prod (product I)) f (turn I)
  simp only [he, integral_const_mul, integral_dipole g h0 q d, hr] at h
  change (∫ z, f z ∂law I) = _
  linarith only [h]

/-- Multiplying the normalized Ginibre comparison by the vacuum yields a
bound valid even when the coefficient of the center charge vanishes. -/
private theorem ginibre (r : I → ℝ) (q d : XY.Charge I) :
    fourier g.charge (g.weaken (fun i => r i ^ 2)) d * Z g r q ≤
      (Z g r (q*d) + Z g r (q/d)) / 2 := by
  have h := Current.fourier_product_lower g.charge (g.weaken_nonneg (fun i => r i ^ 2)) q d
  rw [Current.fourier_product] at h
  unfold fourier at h
  rw [← mul_div_assoc, ← add_div, div_right_comm _ _ 2] at h
  exact (div_le_div_iff_of_pos_right (partition_pos _ _ _)).mp h

theorem entry_lower (h0 : 0 ≤ r) (q : XY.Charge I) (i j : I) :
    Z g r q ^ 2 * response g (fun i => r i ^ 2) i j ≤ ∫ z, entry g r (q ^ 2) i j z ∂law I := by
  rw [integral_entry g h0, response, Real.sqrt_sq (h0 i), Real.sqrt_sq (h0 j)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ginibre g r q (evaluation i / evaluation j)) (Z_nonneg g r q))
      (mul_nonneg (h0 i) (h0 j)))
  rw [sq]
  ac_rfl

theorem entry_diagonal (h0 : 0 ≤ r) (q : XY.Charge I) (i : I) :
    Z g r q ^ 2 * response g (fun i => r i ^ 2) i i = ∫ z, entry g r (q ^ 2) i i z ∂law I := by
  rw [integral_entry g h0, response_self g (fun j => sq_nonneg (r j))]
  simp only [div_self', mul_one, div_one, add_self_div_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base
end
