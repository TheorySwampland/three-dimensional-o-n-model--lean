module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Source

/-! Exhaust the complement of the outer insertions by compact sets.
Joint continuity is required only for nonnegative dose increments and
away from the excluded set of positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DoseLimit

open Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram XY
open Critical (Spacing)
open QFTInfra.Foundation
open scoped Topology

variable {β t : ℝ} {T A : ℕ → ℝ} {p : ℕ → Charge Site} {C : ℝ → ℝ}
  {a : ℕ → Spacing} {U : Set (Point 2)} {ρ : ℝ → Point 2 → ℝ}

/-- Ginibre positivity at the actual temperature, passed to one
separated heat mark. -/
theorem PointLimit.nonneg (hp : PointLimit β t T A p a U ρ) (h : DoseLimit β t T A p C)
    {z : Point 2} (hz : z ∈ U) : 0 ≤ ρ 0 z := by
  refine ge_of_tendsto (hp 0 le_rfl z hz 0) ?_
  filter_upwards [h.factor, h.units.eventually_gt_atTop 0,
    (h.units.const_div_atTop t).eventually_lt_const h.positive] with n hn ht hb
  have hb' : 0 ≤ temperature β T n t - 0 * (T n)⁻¹ := by
    rw [temperature, zero_mul, sub_zero]
    exact sub_nonneg.mpr hb.le
  rw [Lattice.single_eq]
  exact mul_nonneg hn (mul_nonneg (Lattice.nonneg _ _ (inv_pos.mpr ht).le hb')
    (inv_nonneg.mpr (pow_pos (a n).property _).le))

private theorem compact_integral {K : Set (Point 2)} (hk : IsCompact K)
    (hc : ∀ u z, z ∈ K → ContinuousAt (Function.uncurry ρ) (u,z)) :
    (∀ u, IntegrableOn (ρ u) K) ∧ Continuous (fun u => ∫ z in K, ρ u z) := by
  have hi (u) : IntegrableOn (ρ u) K :=
    ContinuousOn.integrableOn_compact hk fun z hz =>
      ((hc u z hz).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  refine ⟨hi, continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨D, hd, hU⟩ := exists_compact_mem_nhds u
  have hρ : ContinuousOn (Function.uncurry ρ) (D ×ˢ K) :=
    fun v hv => (hc v.1 v.2 hv.2).continuousWithinAt
  obtain ⟨M, hm⟩ := (hd.prod hk).bddAbove_image hρ.norm
  refine continuousAt_of_dominated (bound := fun _ => M)
    (Eventually.of_forall fun v => (hi v).aestronglyMeasurable) ?_
    (integrableOn_const hk.measure_ne_top) ?_
  · filter_upwards [hU] with v hv
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact hm (mem_image_of_mem _ (mk_mem_prod hv hz))
  · filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact (hc u z hz).comp (f := fun v : ℝ => (v,z)) (continuous_id.prodMk continuous_const).continuousAt

/-- The continuum region estimate, without any hypothesis on the total
heat integral. Freeze the kernel at zero on negative increments. -/
theorem region_of_point (h : DoseLimit β t T A p C)
    (ho : IsOpen U) (hu : ∀ᵐ z ∂volume, z ∈ U)
    (hc : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ U))
    (hp : PointLimit β t T A p a U ρ) :
    ∃ Ω, Region volume Ω (fun u => ρ (max u 0)) C := by
  let _ := ho.locallyCompactSpace
  let Ω (k : ℕ) := Subtype.val '' compactCovering U k
  have hk (k) : IsCompact (Ω k) :=
    (isCompact_compactCovering U k).image continuous_subtypeVal
  have hs (k) : Ω k ⊆ U := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  have he : AECover volume atTop Ω := by
    refine ⟨?_, fun k => (hk k).measurableSet⟩
    filter_upwards [hu] with z hz
    obtain ⟨k, hzk⟩ := exists_mem_compactCovering (⟨z, hz⟩ : U)
    filter_upwards [eventually_ge_atTop k] with l hl
    exact ⟨⟨z, hz⟩, compactCovering_subset U hl hzk, rfl⟩
  let g (u : ℝ) := ρ (max u 0)
  have hg : ContinuousOn (Function.uncurry g) (univ ×ˢ U) :=
    hc.comp ((continuous_fst.max continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨le_max_right _ _, hz.2⟩)
  have ht (k) := compact_integral (ρ := g) (hk k) (fun _ z hz =>
    hg.continuousAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _, hs k hz⟩))
  refine ⟨Ω, he, ?_, fun k => (ht k).1 0, fun k => (ht k).2, fun k => ?_⟩
  · simpa only [max_self] using hu.mono fun _ hz => hp.nonneg h hz
  · have hm : PointLimit β t T A p a (Ω k) g := by
      intro u hv z hz i
      simpa only [g, max_eq_left hv] using hp u hv z (hs k hz) i
    filter_upwards [self_mem_nhdsWithin] with s hpos
    exact h.loss_of_point (hk k).measurableSet hm (show 0 < s from hpos).le

/-- The resulting probes for a target point in the separated region. -/
theorem probes_of_point {W : ℝ → Point 2 → ℝ} {z : Point 2} {f : ℝ → ℝ}
    {n : ℕ} {b y K S M : ℝ} (h : DoseLimit β t T A p C)
    (ht : 0 < t) (hy : 0 < y) (hb : 0 ≤ b) (hunit : C 0 = 1)
    (hchange : ∀ x ∈ Icc (0 : ℝ) 1, (1+x)^b * f x = C (increment t y x))
    (ho : IsOpen U) (hu : ∀ᵐ w ∂volume, w ∈ U)
    (hc : ContinuousOn (Function.uncurry ρ) (Ici 0 ×ˢ U))
    (hp : PointLimit β t T A p a U ρ) (hz : z ∈ U)
    (hw : Window volume W z K S) (hK : (3*t*y)⁻¹ ≤ K)
    (hf : Probe n (K * S ^ M) f) (hg : Probe n (K * S ^ M) (localProbe volume W (ρ 0))) :
    ∃ I f g, OneSided n K M S I f g ∧ ρ 0 z = reading g := by
  obtain ⟨Ω, hΩ⟩ := h.region_of_point ho hu hc hp
  have h₀ : ContinuousOn (ρ 0) U :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h' => ⟨le_rfl, h'⟩)
  have hz' : ContinuousAt (ρ (max 0 0)) z := by
    rw [max_self]
    exact h₀.continuousAt (ho.mem_nhds hz)
  have hgp : Probe n (K * S ^ M) (localProbe volume W (ρ (max 0 0))) := by rwa [max_self]
  have hr := hΩ.oneSided (h.uniform ht hy hb hunit hchange) hw hz' hK hf hgp
  simp only [max_self] at hr
  exact ⟨_, _, _, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DoseLimit
