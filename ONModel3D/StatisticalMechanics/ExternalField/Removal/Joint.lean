module

public import ONModel3D.StatisticalMechanics.ExternalField.Removal.Zero
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ScalarDiagram

/-! Joint removal of the field while the temperature and the direction vary.
Every cluster point is a stationary zero-field Gibbs state whose mean along
the limiting direction is at least the spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ}

theorem eq_zeroState_of_le (hβ : 0 < β) (e : Spin N)
    {μ : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ)
    (hm : spontaneousMagnetization N β ≤ ⟪e.val, magnetization μ⟫_ℝ) :
    μ = zeroState β e := by
  refine (zeroState_iff hβ e μ).mp ⟨ht, hg, ?_⟩
  have h₀ := (spontaneousMagnetization_mem_Icc N β).1
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_magnetization_le ht hg) 2
  have hs := mul_le_mul_of_nonneg_left hm h₀
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere, mul_one, real_inner_smul_right,
    real_inner_comm, Real.norm_of_nonneg h₀]
  nlinarith only [hn, hs]

theorem removal {ν : StateFamily N}
    (hpos : ∀ β : ℝ, 0 < β → ∀ (e : Spin N) (h : ℝ), 0 < h →
      IsTranslationInvariant (ν β e h) ∧ IsFieldGibbs β e h (ν β e h))
    (hzero : ∀ β : ℝ, 0 < β → ∀ e : Spin N, ν β e 0 = zeroState β e)
    (hlow : ∀ β : ℝ, 0 < β → ∀ (e : Spin N) (h : ℝ), 0 < h →
      spontaneousMagnetization N β ≤ ⟪e.val, magnetization (ν β e h)⟫_ℝ)
    (hclosed : IsClosed {p : (ℝ × Spin N × ℝ) × ProbabilityMeasure (SpinConfiguration N) |
      IsFieldGibbs p.1.1 p.1.2.1 p.1.2.2 p.2})
    (hz : ∀ (β : ℝ) (e : Spin N) (μ : ProbabilityMeasure (SpinConfiguration N)),
      IsFieldGibbs β e 0 μ ↔ IsGibbsState β μ) :
    ∀ β : ℝ, 0 < β → ∀ e : Spin N,
      ContinuousWithinAt (fun z : ℝ × Spin N × ℝ => ν z.1 z.2.1 z.2.2)
        {z | 0 ≤ z.2.2} (β, e, 0) := by
  intro β hβ e
  let f (z : ℝ × Spin N × ℝ) := ν z.1 z.2.1 z.2.2
  let l := 𝓝[{z : ℝ × Spin N × ℝ | 0 ≤ z.2.2}] (β, e, (0:ℝ))
  have hl : l ≤ 𝓝 (β, e, (0:ℝ)) := nhdsWithin_le_nhds
  have hb : ∀ᶠ z in l, 0 < z.1 :=
    hl ((continuous_fst.tendsto (β, e, (0:ℝ))).eventually (lt_mem_nhds hβ))
  have hall : ∀ᶠ z in l, IsTranslationInvariant (f z) ∧
      IsFieldGibbs z.1 z.2.1 z.2.2 (f z) ∧
      spontaneousMagnetization N z.1 ≤ ⟪z.2.1.val, magnetization (f z)⟫_ℝ := by
    filter_upwards [hb, self_mem_nhdsWithin] with z hz₁ hz₂
    obtain ⟨b, u, h⟩ := z
    rcases (show 0 ≤ h from hz₂).eq_or_lt with rfl | hh
    · obtain ⟨ht, hg, hm⟩ := zeroState_spec hz₁ u
      change IsTranslationInvariant (ν b u 0) ∧ IsFieldGibbs b u 0 (ν b u 0) ∧
        spontaneousMagnetization N b ≤ ⟪u.val, magnetization (ν b u 0)⟫_ℝ
      rw [hzero b hz₁ u, hm, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow, mul_one]
      exact ⟨ht, (hz b u _).mpr hg, le_rfl⟩
    · exact ⟨(hpos b hz₁ u h hh).1, (hpos b hz₁ u h hh).2, hlow b hz₁ u h hh⟩
  change Tendsto f l (𝓝 (ν β e 0))
  rw [hzero β hβ e]
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => Set.mem_univ _) fun μ _ hμ => ?_
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hid : Tendsto id (U : Filter (ℝ × Spin N × ℝ)) (𝓝 (β, e, (0:ℝ))) := hU.trans hl
  have hs := (isClosed_translationInvariant N).mem_of_tendsto ht
    ((hall.filter_mono hU).mono fun _ h => h.1)
  have hg : IsFieldGibbs β e 0 μ := hclosed.mem_of_tendsto (hid.prodMk_nhds ht)
    ((hall.filter_mono hU).mono fun _ h => h.2.1)
  refine eq_zeroState_of_le hβ e hs ((hz β e μ).mp hg) ?_
  have hc : ContinuousAt (spontaneousMagnetization N) β :=
    (continuousOn_all N).continuousAt (Ioi_mem_nhds hβ)
  have h₁ : Tendsto (fun z : ℝ × Spin N × ℝ => spontaneousMagnetization N z.1) U
      (𝓝 (spontaneousMagnetization N β)) :=
    hc.tendsto.comp ((continuous_fst.tendsto (β, e, (0:ℝ))).comp hid)
  have h₂ : Tendsto (fun z : ℝ × Spin N × ℝ => z.2.1.val) U (𝓝 e.val) :=
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).tendsto
      (β, e, (0:ℝ))).comp hid
  exact le_of_tendsto_of_tendsto h₁
    (h₂.inner (((continuous_magnetization N).tendsto μ).comp ht))
    ((hall.filter_mono hU).mono fun _ h => h.2.2)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
