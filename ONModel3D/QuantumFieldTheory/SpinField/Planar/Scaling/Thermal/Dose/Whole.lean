module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform continuity at zero dose in the true homogeneous state, as in
`xy-cft/dose/whole.md`. First choose a fixed large outer box, then a small
amplitude for its thermal table. The final magnetic observation length
can be a fixed fraction of the original length for every bounded dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {u : ℕ → ℕ} {y L δ ε : ℝ}

/-- A single interval of small doses works at all sufficiently large
lengths. Its size is allowed to depend on the requested accuracy. -/
theorem whole_uniform (hν : IsFreeBoundaryState betaChi ν)
    (hT : Tendsto T atTop atTop) (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M)
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ R in atTop, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      |(∫ σ, window ν R σ ∂(Reheat.row T t R).toMeasure) -
        (∫ σ, window ν R σ ∂ν.toMeasure)| ≤ ε := by
  obtain ⟨C,hC,hA⟩ := ha
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (729 * C * Critical.slidingConstant)
  obtain ⟨M,hM,hM',hF⟩ := ((eventually_gt_atTop 0).and
    ((hsmall.eventually_le_const (half_pos hε)).and
      ((tendsto_add_atTop_nat 1).eventually hf))).exists
  obtain ⟨δ,hδ,_,hδ'⟩ := hF.uniform (half_pos hε)
  have hm : Tendsto (fun R : ℕ => M*R) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hM) tendsto_id
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0, hδ', hm.eventually hA,
    Ring.eventually_band (u := id) betaChi_pos hT δ] with R hR hst harm hb t ht
  have hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi :=
    ⟨((half_pos betaChi_pos).le.trans (hb t ht).1).trans (hb t ht).2.1,(hb t ht).2.2⟩
  have he := window_exterior hν hM hR hβ hC harm
  rw [abs_of_nonpos (sub_nonpos.mpr (homogeneous_le hν hβ))]
  linarith only [he,(abs_le.mp (hst t ht)).1,hM']

/-- The dose can move with the actual lattice length all the way to zero. -/
theorem whole_zero (hν : IsFreeBoundaryState betaChi ν)
    (hT : Tendsto T atTop atTop) (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M)
    (hu : Tendsto u atTop atTop) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≥] 0)) :
    Tendsto (fun i => (∫ σ, window ν (u i) σ ∂(Reheat.row T (s i) (u i)).toMeasure) -
      (∫ σ, window ν (u i) σ ∂ν.toMeasure)) atTop (𝓝 0) := by
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδ'⟩ := whole_uniform hν hT ha hf (half_pos hε)
  filter_upwards [hu.eventually hδ',ht.eventually_le_const hδ,hpos] with i hi hi' hn
  rw [Real.dist_eq,sub_zero]
  exact (hi (s i) ⟨hn,hi'⟩).trans_lt (half_lt_self hε)

/-- At the shorter integer radius, the *same* homogeneous coupling
has a dose as small as prescribed. The exponent is only used on u. -/
theorem rescale (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hy : 0 < y) (hr : Ratio T u y) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ a > (1 : ℕ), ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 L, ∃ s ∈ Set.Icc 0 δ,
      temperature betaChi T (u i) t = temperature betaChi T (u i / a) s := by
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop 1).and
    (((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (L/δ))).exists
  have hu' : Tendsto (fun i => u i / a) atTop atTop :=
    (Nat.tendsto_div_const_atTop (zero_lt_one.trans ha).ne').comp hu
  refine ⟨a,ha,?_⟩
  filter_upwards [(hr a ha).eventually_const_lt ha', (hT.comp hu').eventually_gt_atTop 0]
    with i hi hR t ht
  have hpos := (div_nonneg hL hδ.le).trans_lt hi
  refine ⟨t / (T (u i) / T (u i / a)), ⟨div_nonneg ht.1 hpos.le, ?_⟩, ?_⟩
  · exact (div_le_iff₀ hpos).mpr (ht.2.trans ((div_le_iff₀' hδ).mp hi.le))
  change 0 < T (u i / a) at hR
  rw [temperature, temperature, div_div_eq_mul_div, div_right_comm,
    mul_div_cancel_right₀ _ hR.ne']

/-- One observation length works for the full interval of true
temperatures, with no limits of point insertions as hypotheses. -/
theorem short_window (hν : IsFreeBoundaryState betaChi ν)
    (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hy : 0 < y) (hr : Ratio T u y) (ha : OneArm ν)
    (hf : ∀ᶠ M in atTop, Forest ν T M) (hL : 0 ≤ L) :
    ∃ a > (1 : ℕ), ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 L,
      1/2 ≤ ∫ σ, window ν (u i / a) σ ∂(Reheat.row T t (u i)).toMeasure := by
  obtain ⟨δ,hδ,h⟩ := whole_uniform hν hT ha hf (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨a,ha',hsmall⟩ := rescale hT hu hy hr hL hδ
  have hu' : Tendsto (fun i => u i / a) atTop atTop :=
    (Nat.tendsto_div_const_atTop (zero_lt_one.trans ha').ne').comp hu
  refine ⟨a,ha',?_⟩
  filter_upwards [hsmall, hu'.eventually h, hu'.eventually_gt_atTop 0] with i hi hi' hR t ht
  obtain ⟨s,hs,he⟩ := hi t ht
  rw [Reheat.row, he]
  have hl := (abs_le.mp (hi' s hs)).1
  unfold Reheat.row at hl
  linarith only [hl, critical_lower hν hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
