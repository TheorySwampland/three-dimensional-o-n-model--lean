module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Diagonal

/-! Cauchy convergence of the split kernel from uniform agreement along all mesoscopic schedules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {a : ℕ → Spacing} {D : Calibration}
  {f : ℕ → ℕ+ → ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {ε : ℝ}

private def Available (a : ℕ → Spacing) (j k : ℕ) (r : ℕ+) : Prop :=
  j ≤ r.val ∧ (a k).val * (r.val : ℝ) ≤ 1 / ((j : ℝ) + 1)

private theorem fits_of_available (D : Calibration) {m : ℕ → ℕ} {R : ℕ → ℕ+}
    (hm : Tendsto m atTop atTop) (hR : ∀ᶠ k in atTop, Available a (m k) k (R k)) :
    Fits D a (.growing R) := by
  refine ⟨tendsto_atTop.mpr fun r => ?_, ?_⟩
  · filter_upwards [hR, hm.eventually (eventually_ge_atTop r.val)] with k hk hj
    exact (PNat.coe_le_coe _ _).mp (hj.trans hk.1)
  · exact squeeze_zero' (.of_forall fun k => mul_nonneg (a k).property.le (Nat.cast_nonneg _))
      (hR.mono fun _ hk => hk.2) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)

private theorem attainable (h : RowLimit a f g) (ha : Vanishing a)
    (j : ℕ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∃ r : ℕ+,
      Available a j k r ∧ dist (f k r) (g t) < ε := by
  have hd : 0 < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with t ht ht₀ htj
  obtain ⟨R, hR, hr⟩ := Recovery.exists_fixed_width ha (show 0 < t from ht₀)
  filter_upwards [(tendsto_PNat_val_atTop_atTop.comp hR).eventually (eventually_ge_atTop j),
    hr.eventually_le_const (show t < 1 / ((j : ℝ) + 1) from htj),
    Metric.tendsto_nhds.mp (ht R hR hr) _ hε] with k hk hs hdist
  exact ⟨R k, ⟨hk, hs⟩, hdist⟩

private theorem wide_pair (h : RowLimit a f g) (ha : Vanishing a) (hε : 0 < ε)
    (hn : ¬ ∃ s ∈ map g (𝓝[>] (0 : ℝ)), ∀ x ∈ s, ∀ y ∈ s, dist x y < ε) (j : ℕ) :
    ∀ᶠ k in atTop, ∃ r s : ℕ+, Available a j k r ∧ Available a j k s ∧
      ε / 2 ≤ dist (f k r) (f k s) := by
  let U := {t | ∀ᶠ k in atTop, ∃ r : ℕ+, Available a j k r ∧ dist (f k r) (g t) < ε / 4}
  have hm : U ∈ 𝓝[>] (0 : ℝ) := attainable h ha j (by positivity)
  have hh : ∃ t ∈ U, ∃ v ∈ U, ε ≤ dist (g t) (g v) := by
    by_contra! hsmall
    refine hn ⟨g '' U, image_mem_map hm, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
    exact hsmall t ht v hv
  obtain ⟨t, ht, v, hv, htv⟩ := hh
  unfold U at ht hv
  simp only [Set.mem_ofPred_eq] at ht hv
  filter_upwards [ht, hv] with k hk hk'
  obtain ⟨r, hr, hr'⟩ := hk
  obtain ⟨s, hs, hs'⟩ := hk'
  refine ⟨r, s, hr, hs, ?_⟩
  rw [dist_comm] at hr'
  linarith [dist_triangle (g t) (f k r) (g v), dist_triangle (f k r) (f k s) (g v)]

/-- A failure of the Cauchy criterion at arbitrarily small positive physical
widths would give two mesoscopic schedules separated by a fixed amount. -/
theorem RowLimit.cauchy (h : RowLimit a f g) (ha : Vanishing a) (hs : Stable D a f u) :
    Cauchy (map g (𝓝[>] (0 : ℝ))) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro η hη
  by_contra hn
  let P (j k : ℕ) (r s : ℕ+) := Available a j k r ∧ Available a j k s ∧
    η / 2 ≤ dist (f k r) (f k s)
  obtain ⟨m, hm, he⟩ := Recovery.slow_index
    (P := fun j k => ∃ r s, P j k r s) (wide_pair h ha hη hn)
  have hh (k : ℕ) : ∃ r s, (∃ r s, P (m k) k r s) → P (m k) k r s := by
    by_cases hk : ∃ r s, P (m k) k r s
    · obtain ⟨r, s, hp⟩ := hk
      exact ⟨r, s, fun _ => hp⟩
    · exact ⟨1, 1, fun h' => (hk h').elim⟩
  choose R S hRS using hh
  have hp : ∀ᶠ k in atTop, P (m k) k (R k) (S k) := he.mono fun k hk => hRS k hk
  have hr := hs R (fits_of_available D hm (hp.mono fun _ hk => hk.1))
  have ht := hs S (fits_of_available D hm (hp.mono fun _ hk => hk.2.1))
  have hd : Tendsto (fun k => dist (f k (R k)) (f k (S k))) atTop (𝓝 0) := by
    simpa only [dist_sub_right, dist_self] using hr.dist ht
  obtain ⟨k, hk, hlt⟩ := (hp.and (hd.eventually_lt_const (half_pos hη))).exists
  exact hlt.not_ge hk.2.2

theorem RowLimit.exists_limit (h : RowLimit a f g) (ha : Vanishing a) (hs : Stable D a f u) :
    ∃ v : ℝ, Tendsto g (𝓝[>] 0) (𝓝 v) ∧ Tendsto u atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (h.cauchy ha hs)
  exact ⟨v, hv, h.limit ha hs hv⟩

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
