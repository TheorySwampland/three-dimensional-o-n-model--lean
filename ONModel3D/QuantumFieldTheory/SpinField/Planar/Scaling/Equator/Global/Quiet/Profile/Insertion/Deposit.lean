module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local bounds on a continuous source pass to the lattice with
the exact cell normalization. The error estimate also applies
to a signed test direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical MeasureTheory Real Set
open QFTInfra.Foundation (Point)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {L U v ε : ℝ}

def cellUnit (F : Frame) := ((exp F.t)^3)⁻¹ / amp F.ν F.t

theorem cellUnit_pos (F : Frame) : 0 < F.cellUnit :=
  div_pos (inv_pos.mpr (pow_pos (exp_pos _) 3)) (amp_pos ..)

theorem site_le (hρ : 0 < F.ρ) (hi : Integrable f)
    (hu : ∀ x, dist (F.position z) x ≤ F.ρ + exp (-F.t) → f x ≤ U) :
    F.site f z ≤ U * F.cellUnit := by
  rw [site,cellUnit,← mul_div_assoc,← fraction_integral hρ z,← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (site_integrable hρ hi z)
    ((fraction_integrable hρ z).const_mul _) fun x => ?_) (amp_pos ..).le
  rcases le_or_gt (dist (F.position z) x) (F.ρ + exp (-F.t)) with hx | hx
  · exact mul_le_mul_of_nonneg_right (hu x hx) (fraction_mem hρ x z).1
  simp only [fraction_zero hρ hx,mul_zero,le_refl]

theorem le_site (hρ : 0 < F.ρ) (hi : Integrable f)
    (hl : ∀ x, dist (F.position z) x ≤ F.ρ + exp (-F.t) → L ≤ f x) :
    L * F.cellUnit ≤ F.site f z := by
  rw [site,cellUnit,← mul_div_assoc,← fraction_integral hρ z,← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono ((fraction_integrable hρ z).const_mul _)
    (site_integrable hρ hi z) fun x => ?_) (amp_pos ..).le
  rcases le_or_gt (dist (F.position z) x) (F.ρ + exp (-F.t)) with hx | hx
  · exact mul_le_mul_of_nonneg_right (hl x hx) (fraction_mem hρ x z).1
  simp only [fraction_zero hρ hx,mul_zero,le_refl]

theorem site_error (hρ : 0 < F.ρ) (hi : Integrable f)
    (hu : ∀ x, dist (F.position z) x ≤ F.ρ + exp (-F.t) → |f x - v| ≤ ε) :
    |F.site f z - v * F.cellUnit| ≤ ε * F.cellUnit := by
  have hl : (v-ε) * F.cellUnit ≤ F.site f z := le_site hρ hi fun x hx =>
    by linarith only [(abs_le.mp (hu x hx)).1]
  have hr : F.site f z ≤ (v+ε) * F.cellUnit := site_le hρ hi fun x hx =>
    by linarith only [(abs_le.mp (hu x hx)).2]
  rw [sub_mul] at hl
  rw [add_mul] at hr
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩

theorem site_eq_zero (hρ : 0 < F.ρ)
    (h : ∀ x, dist (F.position z) x ≤ F.ρ + exp (-F.t) → f x = 0) :
    F.site f z = 0 := by
  have hh : (fun x => f x * F.fraction x z) = 0 := by
    funext x
    rcases le_or_gt (dist (F.position z) x) (F.ρ + exp (-F.t)) with hx | hx
    · exact (congrArg (· * F.fraction x z) (h x hx)).trans (zero_mul _)
    exact (congrArg (f x * ·) (fraction_zero hρ hx)).trans (mul_zero _)
  rw [site,hh,integral_zero',zero_div]

theorem site_hole (hρ : 0 < F.ρ) {u : ℝ} {w : Site} (hu : 0 < u)
    (h : dist (F.position z) (F.position w) + (F.ρ + exp (-F.t)) ≤ u) :
    F.site (f - F.removed u w f) z = 0 := by
  apply site_eq_zero hρ
  intro x hx
  have he : ‖x - F.position w‖ ≤ u := by
    rw [← dist_eq_norm]
    rw [dist_comm] at hx
    exact (dist_triangle _ (F.position z) _).trans
      ((add_le_add hx le_rfl).trans ((add_comm ..).le.trans h))
  rw [Pi.sub_apply,removed,cut_one hu he,mul_one,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
