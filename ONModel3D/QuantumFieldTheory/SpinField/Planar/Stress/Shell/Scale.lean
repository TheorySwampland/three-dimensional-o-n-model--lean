module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Profile

/-!
# Changing the radius of the two reflected face packets

Each of the two packets scales with dimension three. Its internal
magnetic normalization cancels exactly, before any limits in q or R.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

namespace Plane

variable {K : Kernel 2} {Δ q r u : ℝ}

theorem plane_smul (r q : ℝ) (x : Point 2) :
    plane (r * q) (r • x) = r • plane q x := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp [plane]
    ring
  simp [plane, hi]

private theorem plane_term (hk : Conformal K Δ) (hr : 0 < r) (hu : 0 < u) (hq : u < q)
    (i j : Index) :
    K 4 (packetLabels i j)
      ![plane (r * q) ((r * u) • dir i), plane (r * q) (-((r * u) • dir i)),
        (r * u) • dir j, -((r * u) • dir j)] =
      r ^ (-4 * Δ) * K 4 (packetLabels i j)
        ![plane q (u • dir i), plane q (-(u • dir i)), u • dir j, -(u • dir j)] := by
  have hd := (hk 4 (packetLabels i j) _ (plane_pair_injective hu hq i j)).1 1 0 r
    (by simp) hr
  simp only [Nat.cast_ofNat, Matrix.one_mulVec, add_zero] at hd
  rw [← hd]
  congr 1
  funext k
  fin_cases k <;> simp [← smul_smul, ← smul_neg, plane_smul]

private theorem power_cancel (hr : 0 < r) (Δ : ℝ) :
    r ^ (2 * Δ - 3) * r ^ (2 * Δ - 3) * r ^ (-4 * Δ) = (r ^ 6)⁻¹ := by
  rw [← Real.rpow_add hr, ← Real.rpow_add hr,
    show 2 * Δ - 3 + (2 * Δ - 3) + -4 * Δ = -(6 : ℝ) by ring,
    Real.rpow_neg hr.le, Real.rpow_ofNat]

theorem plane_dilate (hk : Conformal K Δ) (hr : 0 < r) (hu : 0 < u) (hq : u < q)
    (B : ℝ) (A : Tensor) :
    planePair K Δ B A (r * q) (r * u) = (r ^ 6)⁻¹ * planePair K Δ B A q u := by
  simp only [planePair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := plane_term hk hr hu hq i j
  unfold packetLabels at he
  erw [he, ← power_cancel hr Δ]
  simp only [Insertion.Radial.coefficient, amplitude_mul Δ B hr hu]
  ring!

theorem plane_rescale (hk : Conformal K Δ) (hu : 0 < u) (hq : u < q)
    (B : ℝ) (A : Tensor) :
    q ^ 3 * Real.sqrt (planePair K Δ B A q u) =
      8 * Real.sqrt (planePair K Δ B A 2 (2 / q * u)) := by
  have hq' := hu.trans hq
  have he := plane_dilate hk (show 0 < 2 / q by positivity) hu hq B A
  rw [div_mul_cancel₀ _ hq'.ne'] at he
  rw [he, show (2 / q) ^ 6 = ((2 / q) ^ 3) ^ 2 by ring,
    ← inv_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp
  ring

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
