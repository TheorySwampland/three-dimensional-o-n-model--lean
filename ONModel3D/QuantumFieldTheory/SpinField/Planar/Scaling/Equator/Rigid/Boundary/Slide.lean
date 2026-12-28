module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Wave
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Spatial and temporal powers can be integrated separately after
translation of the time coordinate by a continuous function of space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open MeasureTheory Filter Set QFTInfra.Foundation
open Projection.Inversion (plane)

abbrev Space := Fin 2 → ℝ

def tail (x : Point 2) : Space := fun i => x i.succ

def radial (p : Space) : ℝ := ‖WithLp.toLp 2 p‖

theorem tail_continuous : Continuous tail := by unfold tail; fun_prop

theorem radial_continuous : Continuous radial := by
  unfold radial
  exact (PiLp.continuous_toLp 2 _).norm

theorem radial_le (p : Space) : ‖p‖ ≤ radial p :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (WithLp.toLp 2 p) i

theorem split_volume : MeasurePreserving (fun x : Point 2 => (x 0, tail x)) volume
    ((volume : Measure ℝ).prod (volume : Measure Space)) := by
  exact volume_preserving_piFinSuccAbove (fun _ : Fin (2 + 1) => ℝ) 0

theorem tail_nonzero : ∀ᵐ x : Point 2, tail x ≠ 0 :=
  split_volume.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne _ 0))

theorem time_ne {h : Space → ℝ} (hc : Continuous h) :
    ∀ᵐ x : Point 2, x 0 ≠ h (tail x) := by
  have he : ∀ᵐ p ∂(volume : Measure Space).prod (volume : Measure ℝ), p.2 ≠ h p.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr
      (Eventually.of_forall fun p => Measure.ae_ne _ (h p))
    exact (isOpen_ne_fun continuous_snd (hc.comp continuous_fst)).measurableSet
  exact split_volume.quasiMeasurePreserving.ae (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

private theorem shifted {h : Space → ℝ} {f : ℝ → ℝ} {g : Space → ℝ}
    (hc : Continuous h) (hf : Integrable f) (hg : Integrable g)
    (mf : Measurable f) (mg : Measurable g) :
    Integrable (fun x : Point 2 => f (x 0 + h (tail x)) * g (tail x)) := by
  have hi : Integrable (fun p : ℝ × Space => f (p.1 + h p.2) * g p.2)
      ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).mpr ⟨Eventually.of_forall fun p => ?_, ?_⟩
    · exact ((measurePreserving_add_right volume (h p)).integrable_comp_of_integrable hf).mul_const (g p)
    simp only [norm_mul, integral_mul_const, integral_add_right_eq_self (fun x => ‖f x‖)]
    exact hg.norm.const_mul _
  exact split_volume.integrable_comp_of_integrable hi

theorem shifted_power {Δ : ℝ} (hd : Δ < 1) {h : Space → ℝ} (hc : Continuous h) :
    LocallyIntegrable (fun x : Point 2 => |x 0 + h (tail x)| ^ (-Δ) * ‖tail x‖ ^ (-Δ)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have ht : IsCompact ((fun x : Point 2 => x 0 + h (tail x)) '' K) :=
    hK.image ((continuous_apply _).add (hc.comp tail_continuous))
  have hp := hK.image tail_continuous
  have hi : LocallyIntegrable (fun t : ℝ => |t| ^ (-Δ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := Δ) (by simp) (by simpa)
      (Eventually.of_forall fun t => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (-Δ))]
  have hj : LocallyIntegrable (fun p : Space => ‖p‖ ^ (-Δ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := Δ) (by simp [Space])
      (by simp [Space]; linarith) (Eventually.of_forall fun p => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) (-Δ))]
  have hf := (integrable_indicator_iff ht.measurableSet).mpr (hi.integrableOn_isCompact ht)
  have hg := (integrable_indicator_iff hp.measurableSet).mpr (hj.integrableOn_isCompact hp)
  have ha := shifted hc hf hg ((by fun_prop : Measurable (fun t : ℝ => |t| ^ (-Δ))).indicator
      ht.measurableSet) ((by fun_prop : Measurable (fun p : Space => ‖p‖ ^ (-Δ))).indicator hp.measurableSet)
  refine ha.integrableOn.congr_fun ?_ hK.measurableSet
  intro x hx
  dsimp only
  rw [indicator_of_mem (mem_image_of_mem (fun x : Point 2 => x 0 + h (tail x)) hx),
    indicator_of_mem (mem_image_of_mem tail hx)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
