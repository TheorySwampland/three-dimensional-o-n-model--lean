module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
public import UniqueCFT.Selection.PotentialSectorBudget

/-! Bounding the first angular sector on a compact time window. The
contact estimate is local in the center of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

theorem charge_bound (hs : StripEntropy S M) (hb : β ∈ Ioc (0:ℝ) (1/1000000))
    (t : ℝ) :
    ‖smallCharge S β t‖ ≤ exp t ^ 2 * (2*M) * volume.real (Ioc 0 (β/4)) := by
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro θ hθ
  rw [norm_mul,Real.norm_of_nonneg (Sector.growth_nonneg hθ.1.le),Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Sector.growth_le_one
    ⟨hθ.1,by linarith only [hθ.2,hb.2]⟩)).trans (Inner.fullCharge_abs_le hs.site _ _)

theorem integrable (hs : StripEntropy S M) (hb : β ∈ Ioc (0:ℝ) (1/1000000))
    (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => smallCharge S β (t+s)) (Potential.band k) := by
  have hm : Measurable (smallCharge S β) := by
    have hh : Measurable (fun p : ℝ × ℝ =>
        Sector.growth p.2 * Inner.fullCharge S (exp p.1) p.2) :=
      (Sector.growth_measurable.comp measurable_snd).mul
        (Inner.measurable_fullCharge_params hs (measurable_exp.comp measurable_fst) measurable_snd)
    exact hh.stronglyMeasurable.integral_prod_right.measurable
  have hcont : Continuous (fun s => exp (t+s) ^ 2 * (2*M) * volume.real (Ioc 0 (β/4))) := by
    fun_prop
  refine (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono'
    (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  exact .of_forall fun _ => charge_bound hs hb _

/-- The retained hard cut is a genuine upper bound on the charge of
the part of the first sector above the cut. -/
theorem paid (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hb : β ∈ Ioc (0:ℝ) (1/1000000)) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ θ in Ioc 0 (β/4), (Ioi a).indicator (Inner.fullCharge S (exp t)) θ) ≤
      slope S a t := by
  rw [setIntegral_indicator measurableSet_Ioi,slope_profile hs hf ha]
  have hi : IntegrableOn (Inner.fullProfile S (exp t)) (Ioo a (π/2)) := by
    apply IntegrableOn.mono_set _ (Ioo_subset_Ioo_left ha)
    simpa only [one_mul] using Inner.integrable_fullProfile hs.site Inner.unitMask (exp t)
  have hsub : Ioc 0 (β/4) ∩ Ioi a ⊆ Ioo a (π/2) := fun θ h =>
    ⟨h.2,by linarith only [h.1.2,hb.2,pi_gt_three]⟩
  have hn : ∀ θ ∈ Ioo a (π/2), 0 ≤ Inner.fullCharge S (exp t) θ := fun _ hθ =>
    charge_nonneg hs (exp_pos t) ⟨ha.trans_lt hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩
  refine le_trans ?_ (setIntegral_mono_set hi ?_ (show Ioc 0 (β/4) ∩ Ioi a ≤ᵐ[volume] Ioo a (π/2) from .of_forall fun _ h => hsub h))
  · refine setIntegral_mono_on ((charge_integrable hs _ _).mono_set inter_subset_left)
      (hi.mono_set hsub) (measurableSet_Ioc.inter measurableSet_Ioi) ?_
    intro θ hθ
    rw [Inner.fullProfile]
    linarith only [hn _ (hsub hθ)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact mul_nonneg zero_le_two (hn _ hθ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end
