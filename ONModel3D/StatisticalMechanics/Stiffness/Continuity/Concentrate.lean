module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Tail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.PeakFunction

/-! The weighted integrals of the peaks converge to the value at the origin
on every region whose closure meets the common period only there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open scoped Topology

namespace Frame

variable (F : Frame)

/-- The three characters of the frame are trivial at `t`. -/
def Trivial (t : Torus) : Prop := wave F.a t = 1 ∧ wave F.b t = 1 ∧ wave F.normal.v t = 1

private def rate (q η : ℝ) (N : ℕ) : ℝ :=
  8 * (((N:ℝ) + 1) ^ 5 * q ^ N) + 48 / η * (1 / ((N:ℝ) + 1))

private theorem rate_tendsto {q : ℝ} (hq : 0 < q) (h1 : q < 1) (η : ℝ) :
    Tendsto (rate q η) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 (by rwa [abs_of_pos hq] : |q| < 1))
  have h5 : Tendsto (fun N : ℕ => ((N:ℝ) + 1) ^ 5 * q ^ N) atTop (𝓝 0) := by
    have hd := h.div_const q
    rw [zero_div] at hd
    refine hd.congr fun N => ?_
    rw [pow_succ q,Nat.cast_add_one]
    field_simp
  have hs := (h5.const_mul 8).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (48 / η))
  rw [mul_zero,mul_zero,add_zero] at hs
  exact hs

theorem peak_uniform {C : Set Torus} (hC : IsCompact C) (h0 : ∀ t ∈ C, ¬ F.Trivial t) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ C, F.peak N t ≤ e N := by
  let m (t : Torus) : ℝ := ‖1 - wave F.a t‖ ^ 2 + ‖1 - wave F.b t‖ ^ 2 +
    ‖1 - wave F.normal.v t‖ ^ 2
  have hm : Continuous m := by
    have h (x : Site) : Continuous fun t => ‖1 - wave x t‖ ^ 2 :=
      (continuous_const.sub (continuous_wave x)).norm.pow 2
    exact ((h _).add (h _)).add (h _)
  have hp : ∀ t ∈ C, 0 < m t := by
    intro t ht
    refine lt_of_le_of_ne (by positivity) fun he => h0 t ht ?_
    have h1 := sq_nonneg ‖1 - wave F.a t‖
    have h2 := sq_nonneg ‖1 - wave F.b t‖
    have h3 := sq_nonneg ‖1 - wave F.normal.v t‖
    have hz {z : ℂ} (hz : ‖1 - z‖ ^ 2 = 0) : z = 1 :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
    change 0 = _ + _ + _ at he
    exact ⟨hz (by linarith),hz (by linarith),hz (by linarith)⟩
  obtain ⟨η₀,hη₀,hle⟩ := hC.exists_forall_le' hm.continuousOn hp
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  let q := 1 - η / 12
  have hq : 0 < q := by unfold q; linarith
  have hq1 : q < 1 := by unfold q; linarith
  refine ⟨rate q η,rate_tendsto hq hq1 η,fun N hN t ht => ?_⟩
  have hs : η ≤ m t := (min_le_left _ _).trans (hle t ht)
  have hN0 : (0:ℝ) ≤ N := N.cast_nonneg
  have h4 (x : Site) : ‖1 + wave x t‖ ^ 2 ≤ 4 := by
    rw [norm_one_add_sq (norm_wave x t)]
    linarith [sq_nonneg ‖1 - wave x t‖]
  have hsq : (2 * (N:ℝ) + 1) ^ 2 ≤ 4 * ((N:ℝ) + 1) ^ 2 := by nlinarith
  have hd0 := disk_nonneg (norm_resolvent_lt (v := F.normal.v) (norm_radius N) t)
  have hcase : η / 3 ≤ ‖1 - wave F.a t‖ ^ 2 ∨ η / 3 ≤ ‖1 - wave F.b t‖ ^ 2 ∨
      η / 3 ≤ ‖1 - wave F.normal.v t‖ ^ 2 := by
    by_contra! h
    change η ≤ _ + _ + _ at hs
    linarith [h.1,h.2.1,h.2.2]
  have hfirst {x : Site} (hx : η / 3 ≤ ‖1 - wave x t‖ ^ 2) : ‖1 + wave x t‖ ^ 2 ≤ 4 * q := by
    rw [norm_one_add_sq (norm_wave x t)]
    unfold q
    linarith
  have hbig (hb : F.bump N t ≤ (2 * (N:ℝ) + 1) ^ 2 * q ^ N) : F.peak N t ≤ rate q η N := by
    have h1 := mul_le_mul (disk_radius_le N t F.normal.v) hb (F.bump_nonneg N t) (by positivity)
    have h2 : 2 * ((N:ℝ) + 1) ^ 3 * ((2 * (N:ℝ) + 1) ^ 2 * q ^ N) ≤
        8 * (((N:ℝ) + 1) ^ 5 * q ^ N) := by
      have h3 : 2 * ((N:ℝ) + 1) ^ 3 * ((2 * (N:ℝ) + 1) ^ 2 * q ^ N) ≤
          2 * ((N:ℝ) + 1) ^ 3 * ((4 * ((N:ℝ) + 1) ^ 2) * q ^ N) := by gcongr
      exact h3.trans_eq (by ring)
    refine (h1.trans h2).trans (le_add_of_nonneg_right ?_)
    positivity
  rcases hcase with h | h | h
  · exact hbig (F.bump_le N (.inl ⟨hfirst h,h4 _⟩))
  · exact hbig (F.bump_le N (.inr ⟨h4 _,hfirst h⟩))
  · have hb := F.bump_le N (q := 1) (.inl ⟨by simpa using h4 F.a,h4 F.b⟩)
    rw [one_pow,mul_one] at hb
    have h1 := mul_le_mul (disk_radius_away N hN (by positivity) h) (hb.trans hsq)
      (F.bump_nonneg N t) (by positivity)
    refine h1.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (by positivity)))
    have hne : (N:ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The peaks reproduce the value at the origin on such a region. -/
theorem tendsto_peak {s : Set Torus} (hs : MeasurableSet s) (h0 : s ∈ 𝓝 0) {m : ℝ} (hm : 0 < m)
    (hmass : ∀ N, ∫ t in s, F.peak N t ∂haar = m)
    (hz : ∀ t ∈ closure s, F.Trivial t → t = 0) {Y : Torus → ℝ} (hY : Integrable Y haar) {y : ℝ}
    (hy : Tendsto Y (𝓝 0) (𝓝 y)) :
    Tendsto (fun N => ∫ t in s, F.peak N t * Y t ∂haar) atTop (𝓝 (m * y)) := by
  have h := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto (μ := haar) (l := atTop)
    (φ := fun N t => m⁻¹ * F.peak N t) (g := Y) (x₀ := 0) (a := y) hs hs subset_rfl
    (mem_nhdsWithin_of_mem_nhds h0) (measure_ne_top _ _)
    (.of_forall fun N t _ => mul_nonneg (inv_nonneg.mpr hm.le) (F.peak_nonneg N t)) ?_ ?_
    (.of_forall fun N => (continuous_const.mul (F.continuous_peak N)).aestronglyMeasurable)
    hY.integrableOn (hy.mono_left nhdsWithin_le_nhds)
  · have h' := h.const_mul m
    refine h'.congr fun N => ?_
    simp only [smul_eq_mul,mul_assoc]
    rw [integral_const_mul,mul_inv_cancel_left₀ hm.ne']
  · intro u hu hu0
    obtain ⟨e,he,hb⟩ := F.peak_uniform ((isClosed_closure (s := s)).sdiff hu).isCompact
      fun t ht hT => ht.2 (hz t ht.1 hT ▸ hu0)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl : Tendsto (fun N => m⁻¹ * e N) atTop (𝓝 0) := by simpa using he.const_mul m⁻¹
    filter_upwards [hl.eventually_lt_const hε,eventually_ge_atTop 1] with N h1 hN t ht
    rw [Pi.zero_apply,dist_zero_left,Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hm.le) (F.peak_nonneg N t))]
    exact (mul_le_mul_of_nonneg_left (hb N hN t ⟨subset_closure ht.1,ht.2⟩)
      (inv_nonneg.mpr hm.le)).trans_lt h1
  · refine tendsto_const_nhds.congr fun N => ?_
    rw [integral_const_mul,hmass,inv_mul_cancel₀ hm.ne']

end Frame
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
