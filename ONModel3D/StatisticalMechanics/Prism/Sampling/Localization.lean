module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Moments
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Limit
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Translate
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Point
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Linear

/-! Two-sided localization of the weak limit on the imaginary axis.
This uses one common subsequence for all tests, prism/sampling.md,
lines 74–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

open Complex
open scoped ContDiff

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C ε : ℝ}
  {f : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {h : ℝ → ℂ}
variable {G : (ℝ → ℂ) → ℂ}

theorem tsupport_neg (hsub : tsupport h ⊆ Set.Icc (-ε) ε) :
    tsupport (fun x => h (-x)) ⊆ Set.Icc (-ε) ε := by
  intro x hx
  have hh : -x ∈ tsupport h := tsupport_comp_subset_preimage h continuous_neg hx
  exact abs_le.mp ((abs_neg x).symm.le.trans (abs_le.mpr (hsub hh)))

theorem Samples.zero_right (p : Samples r B C f a) (hc : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε)
    {v : ℝ → ℂ} (hv : ∀ t, Tendsto (fun n => smooth (f n) h t) atTop (𝓝 (v t)))
    {t : ℝ} (ht : ε < t) : v t = 0 := by
  obtain ⟨K,hK⟩ := p.wave_bounds hc hs he hsub
  have hl : LipschitzWith ⟨K,hK.nonneg⟩ v := by
    refine LipschitzWith.of_dist_le_mul fun s u => ?_
    rw [dist_eq_norm,Real.dist_eq]
    refine le_of_tendsto ((hv s).sub (hv u)).norm ?_
    filter_upwards [hK.regular] with n hn
    exact norm_smooth_sub_le hn.2.1 hn.2.2.2.2.1 s u
  exact hK.zero_right hl.continuous hv t
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right ht zero_lt_two))

theorem AxisLimit.localized (hl : AxisLimit f G) (p : Samples r B C f a)
    (q : Samples r B C (fun n z => f n (-z)) b) (hc : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε)
    {t : ℝ} (ht : ε < |t|) : G (fun x => h (x+t)) = 0 := by
  rcases lt_abs.mp ht with ha | ha
  · exact p.zero_right hc hs he hsub (hl.shift hc hs) ha
  · have hv (s : ℝ) : Tendsto
        (fun n => smooth (fun z => f n (-z)) (fun x => h (-x)) s) atTop
        (𝓝 (G (fun x => h (x + -s)))) := by
      simpa only [smooth_neg] using hl.shift hc hs (-s)
    have hz := q.zero_right (hc.comp contDiff_id.neg) (hs.comp_homeomorph (Homeomorph.neg ℝ))
      he (tsupport_neg hsub) hv (show ε < -t by linarith)
    simpa only [neg_neg] using hz

theorem AxisLimit.atOrigin (hl : AxisLimit f G) (p : Samples r B C f a)
    (q : Samples r B C (fun n z => f n (-z)) b) : AtOrigin G := by
  constructor
  · intro u v hu su hv sv
    refine tendsto_nhds_unique (hl (hu.add hv) (su.add sv))
      (((hl hu su).add (hl hv sv)).congr' ?_)
    filter_upwards [p.axis] with n hn
    exact (smooth_add hn.1 hn.2 hu su hv sv 0).symm
  · intro u hu su c
    have hm : ContDiff ℝ ∞ (fun x => c * u x) := contDiff_const.mul hu
    exact tendsto_nhds_unique (hl hm su.mul_left) (((hl hu su).const_mul c).congr'
      (Eventually.of_forall fun n => (smooth_smul_unconditional (f n) u c 0).symm))
  · refine ⟨C / ‖(2 : ℂ) * Real.pi‖,fun {u} hu su => le_of_tendsto (hl hu su).norm ?_⟩
    filter_upwards [p.axis] with n hn
    exact norm_smooth_le hn.1 hn.2 hu su 0
  · intro u hu su ha
    obtain ⟨t,δ,g,hd,ht,hg,hb,rfl⟩ := exists_shift_away hu su ha
    exact hl.localized p q hg (.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport g).trans hb)) hd hb ht

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
