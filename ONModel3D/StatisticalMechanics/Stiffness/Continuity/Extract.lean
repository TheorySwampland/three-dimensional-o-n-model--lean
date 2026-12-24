module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Concentrate

/-! Extraction of the values of a density. A frame whose characters separate
points reads one value. If the characters share one nontrivial period, the
peaks read the mean of the two values that differ by this period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

namespace Frame

variable {F : Frame} {Y : Torus → ℝ} {u : Torus}

theorem integral_peak_sub (hY : Integrable Y haar) (N : ℕ) (u : Torus) :
    Integrable (fun t => F.peak N (t - u) * Y t) haar ∧
      ∫ t, F.peak N (t - u) * Y t ∂haar = ∫ t, F.peak N t * Y (t + u) ∂haar := by
  constructor
  · obtain ⟨M,hM⟩ := (isCompact_range (F.continuous_peak N)).isBounded.exists_norm_le
    exact hY.bdd_mul ((F.continuous_peak N).comp (continuous_id.sub continuous_const)
      ).aestronglyMeasurable (.of_forall fun t => hM _ (Set.mem_range_self _))
  · rw [← integral_add_right_eq_self (fun t => F.peak N (t - u) * Y t) u]
    simp only [add_sub_cancel_right]

theorem tendsto_translate (hu : ContinuousAt Y u) :
    Tendsto (fun t => Y (t + u)) (𝓝 0) (𝓝 (Y u)) := by
  have h : ContinuousAt (fun t : Torus => t + u) 0 :=
    (continuous_id.add continuous_const).continuousAt
  have hc : Tendsto (fun t : Torus => t + u) (𝓝 0) (𝓝 u) := by simpa using h.tendsto
  exact hu.tendsto.comp hc

/-- The characters of the frame separate the points of the torus. -/
theorem tendsto_single (hF : ∀ t, F.Trivial t → t = 0) (hY : Integrable Y haar)
    (hu : ContinuousAt Y u) :
    Tendsto (fun N => ∫ t, F.peak N (t - u) * Y t ∂haar) atTop (𝓝 (Y u)) := by
  have h := F.tendsto_peak MeasurableSet.univ univ_mem one_pos
    (fun N => by rw [Measure.restrict_univ,F.integral_peak]) (fun t _ => hF t)
    (hY.comp_add_right u) (tendsto_translate hu)
  simp only [Measure.restrict_univ,one_mul] at h
  exact h.congr fun N => ((integral_peak_sub hY N u).2).symm

/-- One nontrivial common period of the three characters. -/
structure HalfPeriod (F : Frame) where
  shift : Torus
  mark : Site
  trivial : F.Trivial shift
  mark_shift : wave mark shift = -1
  only : ∀ t, F.Trivial t → t = 0 ∨ t = shift
  twice : shift + shift = 0

namespace HalfPeriod

variable (h : F.HalfPeriod)

/-- A measurable half of the torus exchanged with its complement by the period. -/
def side : Set Torus :=
  {t | 0 < (wave h.mark t).re} ∪ ({t | (wave h.mark t).re = 0} ∩ {t | 0 < (wave h.mark t).im})

theorem measurable_side : MeasurableSet h.side := by
  have hr := (Complex.continuous_re.comp (continuous_wave h.mark)).measurable
  have hi := (Complex.continuous_im.comp (continuous_wave h.mark)).measurable
  exact (hr measurableSet_Ioi).union
    ((hr (measurableSet_singleton 0)).inter (hi measurableSet_Ioi))

theorem add_mem_side (t : Torus) : t + h.shift ∈ h.sideᶜ ↔ t ∈ h.side := by
  have hs : wave h.mark (t + h.shift) = -wave h.mark t := by
    rw [wave_add_right,h.mark_shift,mul_neg_one]
  have hn : (wave h.mark t).re ^ 2 + (wave h.mark t).im ^ 2 = 1 := by
    have he := Complex.sq_norm (wave h.mark t)
    rw [norm_wave,Complex.normSq_apply] at he
    linarith
  simp only [side,Set.mem_compl_iff,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,hs,
    Complex.neg_re,Complex.neg_im,not_or,not_and,not_lt,neg_eq_zero]
  constructor
  · rintro ⟨h1,h2⟩
    rcases (show 0 ≤ (wave h.mark t).re by linarith).eq_or_lt with h3 | h3
    · right
      refine ⟨h3.symm,lt_of_le_of_ne (by linarith [h2 h3.symm]) fun h4 => ?_⟩
      rw [← h3,← h4] at hn
      norm_num at hn
    · exact .inl h3
  · rintro (h1 | ⟨h1,h2⟩)
    · exact ⟨by linarith,fun h3 => absurd h3 h1.ne'⟩
    · exact ⟨by linarith,fun _ => by linarith⟩

theorem integral_compl (f : Torus → ℝ) :
    ∫ t in h.sideᶜ, f t ∂haar = ∫ t in h.side, f (t + h.shift) ∂haar := by
  rw [← integral_indicator h.measurable_side.compl,← integral_indicator h.measurable_side,
    ← integral_add_right_eq_self _ h.shift]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ h.side
  · simp only [Set.indicator_of_mem ht,Set.indicator_of_mem ((h.add_mem_side t).mpr ht)]
  · simp only [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem (mt (h.add_mem_side t).mp ht)]

theorem peak_shift (N : ℕ) (t : Torus) : F.peak N (t + h.shift) = F.peak N t := by
  obtain ⟨h1,h2,h3⟩ := h.trivial
  simp only [peak,bump_eq,wave_add_right,h1,h2,h3,mul_one]

theorem mass (N : ℕ) : ∫ t in h.side, F.peak N t ∂haar = 1 / 2 := by
  have hi : Integrable (F.peak N) haar := by
    simpa only [mul_one] using density_one.integrable_mul (F.continuous_peak N)
  have hs := integral_add_compl h.measurable_side hi
  rw [h.integral_compl,F.integral_peak] at hs
  simp only [h.peak_shift] at hs
  linarith

theorem side_mem : h.side ∈ 𝓝 0 := by
  have hc : ContinuousAt (fun t => (wave h.mark t).re) 0 :=
    (Complex.continuous_re.comp (continuous_wave h.mark)).continuousAt
  filter_upwards [hc.eventually_const_lt (u := 0) (by simp)] with t ht
  exact .inl ht

theorem closure_side (t : Torus) (ht : t ∈ closure h.side) (hT : F.Trivial t) : t = 0 := by
  have hc : IsClosed {t | 0 ≤ (wave h.mark t).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_wave h.mark))
  have hs : h.side ⊆ {t | 0 ≤ (wave h.mark t).re} := by
    rintro t (h1 | ⟨h1,_⟩)
    · exact (show 0 < (wave h.mark t).re from h1).le
    · exact (show (wave h.mark t).re = 0 from h1).ge
  have h0 : 0 ≤ (wave h.mark t).re := closure_minimal hs hc ht
  refine (h.only t hT).resolve_right fun he => ?_
  rw [he,h.mark_shift] at h0
  norm_num at h0

/-- The peaks read the mean of the two values. -/
theorem tendsto_double (hY : Integrable Y haar) (hu : ContinuousAt Y u)
    (hu' : ContinuousAt Y (u + h.shift)) :
    Tendsto (fun N => ∫ t, F.peak N (t - u) * Y t ∂haar) atTop
      (𝓝 ((Y u + Y (u + h.shift)) / 2)) := by
  have h1 := F.tendsto_peak h.measurable_side h.side_mem (by norm_num : (0:ℝ) < 1 / 2) h.mass
    h.closure_side (hY.comp_add_right u) (tendsto_translate hu)
  have h2 := F.tendsto_peak h.measurable_side h.side_mem (by norm_num : (0:ℝ) < 1 / 2) h.mass
    h.closure_side (hY.comp_add_right (u + h.shift)) (tendsto_translate hu')
  have hs := h1.add h2
  rw [show 1 / 2 * Y u + 1 / 2 * Y (u + h.shift) = (Y u + Y (u + h.shift)) / 2 by ring] at hs
  refine hs.congr fun N => ?_
  have hi : Integrable (fun t => F.peak N t * Y (t + u)) haar := by
    simpa only [add_sub_cancel_right] using (integral_peak_sub hY N u).1.comp_add_right u
  rw [(integral_peak_sub hY N u).2,← integral_add_compl h.measurable_side hi,h.integral_compl]
  simp only [h.peak_shift,add_assoc,add_comm h.shift u]

end HalfPeriod
end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
