module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Cut

/-! The Jacobian uses the absolute scale. The sign of the scale stays in the derivative and velocity so the same change of variables applies to both annular profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open scoped Topology ContDiff
open Multiple.Expansion.Window.Table (ringRegion ring_compact)
open Tower.Charge (charge T weight Empty)
open Tier.Ward (Velocity)



variable {t : ℝ} {g : RealTest} {ι : Type} {m : ℕ}

def resize (t : ℝ) (g : RealTest) (x : Point 2) := g (t⁻¹ • x)

theorem resize_smooth (t : ℝ) (g : RealTest) :
    ContDiff ℝ ∞ (resize t g) :=
  (g.smooth _).comp (f := fun x : Point 2 => t⁻¹ • x) (by fun_prop)

theorem resize_compact (ht : t ≠ 0) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport (resize t g) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hg.isCompact.image (show Continuous (fun x : Point 2 => t • x) by fun_prop)) ?_
  intro x hx
  exact ⟨t⁻¹ • x, subset_tsupport _ hx, smul_inv_smul₀ ht x⟩

theorem resize_partial (ht : t ≠ 0) (g : RealTest) (u : Point 2) (i : Fin 3) :
    fderiv ℝ (resize t g) (t • u) (axis i) = t⁻¹ * wardPartial ℝ i g u := by
  let L : Point 2 → Point 2 := fun x => t⁻¹ • x
  have hL : HasFDerivAt L (t⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) (t • u) :=
    (hasFDerivAt_id (𝕜 := ℝ) (t • u)).const_smul t⁻¹
  have h := (g.differentiableAt (x := L (t • u))).hasFDerivAt.comp (t • u) hL
  change fderiv ℝ (⇑g ∘ L) _ _ = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, wardPartial_apply]
  rw [show L (t • u) = u from inv_smul_smul₀ ht _]
  rfl

theorem scaled_integral (F : Point 2 → ℝ) (ht : t ≠ 0) :
    (∫ x, F x) = ∫ u, |t|^3 * F (t • u) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integral_const_mul, Measure.integral_comp_smul, hdim, smul_eq_mul,
    abs_inv, abs_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (abs_ne_zero.mpr ht))]

theorem charge_scaled (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V v : Point 2 → Point 2) (g : RealTest)
    (ht : t ≠ 0) (hv : ∀ x, V (t • x) = t • v x) :
    charge H τ l y V (resize t g) =
      ∫ u, ∑ i, ∑ j, |t| ^ 3 / 2 * H (m+1) (Fin.cons (τ (i,j)) l) (Fin.cons (t • u) y) *
        v u j * wardPartial ℝ i g u := by
  rw [charge, scaled_integral _ ht]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [T, Tower.Charge.weight, resize_partial ht, hv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm t⁻¹ _ t _, inv_mul_cancel₀ ht, one_mul]
  ring
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
