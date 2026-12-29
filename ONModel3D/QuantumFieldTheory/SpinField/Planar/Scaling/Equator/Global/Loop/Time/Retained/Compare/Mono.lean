module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare.Hard

/-! Enlarging the discarded angular interval adds nonnegative site gains.
Pass this comparison through the arm limit and then the time kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Time.Solo Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M α p ε d v C t : ℝ}

open Filter Inner

theorem loss_mono (hs : StripEntropy S M) (hv : 0 < v) (he : 0 < ε)
    (hle : ε ≤ d) (u : ℝ) : loss S ε v u ≤ loss S d v u := by
  have hd := he.trans_le hle
  have hm := (Probe.Front.mask_valid he.le).complement
  have hn := (Probe.Front.mask_valid hd.le).complement
  refine div_le_div_of_nonneg_right ?_ hv.le
  refine le_of_tendsto_of_tendsto ((back_law hs he.le u).tendsto_limit hv.le)
    ((back_law hs hd.le u).tendsto_limit hv.le) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  unfold back relativeContact weightedContact
  refine integral_mono (integrable_capReading hs.site (window_wing _ _ _) _ _
    (hm.at_radius _) (hm.abs_le_one _)) (integrable_capReading hs.site (window_wing _ _ _) _ _
    (hn.at_radius _) (hn.abs_le_one _)) ?_
  intro ω
  have ht := sites_disjoint (window_wing _ _ _) (window_wing _ _ _)
    (wing_disjoint (exp u) (mul_nonneg hb (exp_pos u).le) (mul_nonneg hv.le (exp_pos u).le)).symm ω
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
    (siteGain_nonneg hs.submod (Finset.disjoint_left.mp ht hi))
  apply sub_le_sub_left
  unfold angleMask Probe.Front.mask
  by_cases hθ : tipAngle (exp u) (position ω i) ∈ Ioi d
  · rw [indicator_of_mem hθ,indicator_of_mem (Ioi_subset_Ioi hle hθ)]
  rw [indicator_of_notMem hθ]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem mono (hs : StripEntropy S M) (ha : 0 < α) (hv : 0 < v) (he : 0 < ε)
    (hle : ε ≤ d) (h : Weighted α (straightLog S) t) :
    smooth α (loss S ε v) t ≤ smooth α (loss S d v) t :=
  smooth_mono ha (hard hs ha hv he h).1 (hard hs ha hv (he.trans_le hle) h).1
    (loss_mono hs hv he hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Compare
end
