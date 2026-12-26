module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Convolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! In displacement coordinates the diagonal is the null slice x = 0.
Integrability of the weighted radial kernel follows from the represented
pair itself by first integrating in the translation variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open Collision (pair)
open Collision.Radial (density)

theorem Represents.correlation {μ : FieldLaw 2} {K : Shape} {k : ℝ → ℝ}
    (h : Represents μ K) (hk : ∀ x y : Point 2, x ≠ y → K x y = k (radius (x-y)))
    (f g : RealTest) :
    Integrable (fun x => k (radius x) * ∫ y, f (x+y) * g y) ∧
      pair μ f g = ∫ x, k (radius x) * ∫ y, f (x+y) * g y := by
  let F (u : Point 2 × Point 2) := K u.1 u.2 * f u.1 * g u.2
  let T (u : Point 2 × Point 2) := (u.1 + u.2, u.2)
  have ht : MeasurePreserving T volume volume :=
    measurePreserving_add_prod (volume : Measure (Point 2)) volume
  obtain ⟨hf, hp⟩ := h f g
  have hi : Integrable (F ∘ T) := ht.integrable_comp_of_integrable hf
  have hm : AEStronglyMeasurable F (volume.map T) := by
    rw [ht.map_eq]
    exact hf.aestronglyMeasurable
  have he : (fun x => ∫ y, (F ∘ T) (x,y)) =ᵐ[volume]
      (fun x => k (radius x) * ∫ y, f (x+y) * g y) := by
    filter_upwards [volume.ae_ne (0 : Point 2)] with x hx
    have hxy (y : Point 2) : K (x+y) y = k (radius x) := by
      rw [hk _ _ (by simpa using hx), add_sub_cancel_right]
    simp only [Function.comp_apply, T, F, hxy, mul_assoc, integral_const_mul]
  refine ⟨hi.integral_prod_left.congr he, hp.trans ?_⟩
  calc
    (∫ u, F u) = ∫ u, F u ∂volume.map T := by rw [ht.map_eq]
    _ = ∫ u, (F ∘ T) u := integral_map ht.measurable.aemeasurable hm
    _ = ∫ x, ∫ y, (F ∘ T) (x,y) := integral_prod _ hi
    _ = _ := integral_congr_ae he

theorem transform {p : RealTest} (hp : GaussianProbe p) (r : Spacing) :
    ∃ c : ℝ, 0 < c ∧ ∀ {μ : FieldLaw 2} {K : Shape} {k : ℝ → ℝ}, Represents μ K →
      (∀ x y : Point 2, x ≠ y → K x y = k (radius (x-y))) →
      Integrable (fun x => k (radius x) * weight r.val x) ∧
        pair μ (density r p) (density r p) = c * ∫ x, k (radius x) * weight r.val x := by
  obtain ⟨c, hc, hw⟩ := convolution hp r
  refine ⟨c, hc, ?_⟩
  intro μ K k h hk
  have ht := h.correlation hk (density r p) (density r p)
  simp only [hw, mul_left_comm _ c] at ht
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp ht.1,
    ht.2.trans (integral_const_mul c _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
