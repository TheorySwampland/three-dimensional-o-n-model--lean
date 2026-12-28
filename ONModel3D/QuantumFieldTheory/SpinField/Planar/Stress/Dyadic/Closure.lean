module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Replacement

/-!
# Extension of the moving estimates to integrable supports

For a fixed initial interval one cutoff suffices for all of its radii.
The coefficient and all predictions are then taken to the limit at
fixed radii. The constants of the original comparison are preserved.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter MeasureTheory
open scoped Topology

variable {p : Part} {X U : Observable} {w : ℕ → ℝ} {L : Observable → ℝ}
  {r t n : ℕ} {ε η M : ℝ}

theorem PredictionComparison.extend (h : PredictionComparison (Admissible p)) :
    PredictionComparison (IntegrableProbe p) := by
  obtain ⟨D, hD, hd⟩ := h
  refine ⟨D, hD, ?_⟩
  filter_upwards [hd, eventually_gt_atTop 0] with r hr hr' X hx hs k hk
  refine le_of_tendsto_of_tendsto (hx.tendsto_prediction hs (hr'.trans_le hk) hk)
    ((hx.tendsto_prediction hs hr' le_rfl).const_mul D) ?_
  exact .of_forall fun j => hr _ (hx.admissible_cut j) (orbitCut_dependsOn hs j) k hk

theorem IntegrableProbe.cut_prediction_bound (hx : IntegrableProbe p X)
    (hs : DependsOn X (box r : Set Site)) (hr : 0 < r) (hm : PredictionBound ε r t X M)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, PredictionBound ε r t (orbitCut X j) (M + d) := by
  have hb : ∀ᶠ j in atTop, ∀ k ∈ Set.Icc r t,
      ((k : ℝ) / t) ^ ε * ((k : ℝ) ^ 3 * prediction (orbitCut X j) k) ≤ M + d := by
    refine (eventually_all_finite (Set.finite_Icc r t)).mpr fun k hk => ?_
    have ht := hx.tendsto_prediction hs (hr.trans_le hk.1) hk.1
    exact ((ht.const_mul ((k : ℝ) ^ 3)).const_mul (((k : ℝ) / t) ^ ε)).eventually_le_const
      ((hm.bound k hk.1 hk.2).trans_lt (lt_add_of_pos_right M hd))
  exact hb.mono fun _ hj => ⟨add_nonneg hm.nonneg hd.le, fun k h₁ h₂ => hj k ⟨h₁, h₂⟩⟩

theorem IntegrableProbe.tendsto_prediction_sub_smul (hx : IntegrableProbe p X)
    (hs : DependsOn X (box r : Set Site)) (hU : IsBoundedObservable U)
    (hn : 0 < n) (hr : r ≤ n) {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun j => prediction (orbitCut X j - c j • U) n) atTop (𝓝 (prediction (X - a • U) n)) := by
  have hi := hx.integrable_free hs hn hr
  have ht : Tendsto (fun j => prediction (orbitCut X j - a • U) n)
      atTop (𝓝 (prediction (X - a • U) n)) := by
    refine tendsto_prediction_of_L1 hn (hx.measurable.sub (hU.smul a).1)
      (hi.sub ((hU.smul a).integrable _))
      (f := fun j => orbitCut X j - a • U)
      (fun j => (orbitCut_bounded hx.measurable j).sub (hU.smul a)) ?_
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
    exact orbitCut_L1 hx.measurable hi
  apply ht.congr_dist
  have he := (hc.sub_const a).abs.mul_const (prediction U n)
  rw [sub_self, abs_zero, zero_mul] at he
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) he
  rw [Real.dist_eq]
  exact prediction_substitution (orbitCut_bounded hx.measurable j).1 hU (c j) a n

private theorem remove_slack {a b M : ℝ} (h : ∀ d : ℝ, 0 < d → a ≤ b * (M + d)) :
    a ≤ b * M := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := (ht.const_add M).const_mul b
  rw [add_zero] at hu
  exact ge_of_tendsto hu (show ∀ᶠ d : ℝ in 𝓝[>] 0, a ≤ b * (M + d) from
    Filter.mem_of_superset self_mem_nhdsWithin (fun d hd => h d hd))

theorem UniformElimination.extend (he : UniformElimination (Admissible p) L U ε η)
    (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n) (hU : IsBoundedObservable U) :
    UniformElimination (IntegrableProbe p) (integrableCoefficient L) U ε η := by
  obtain ⟨J, hJ, K, hK, he⟩ := he
  refine ⟨J, hJ, K, hK, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with r h hr t ht X hx hs M hm n hn
  refine ⟨mul_nonneg (by positivity) hm.nonneg, fun k hk hk' => ?_⟩
  have hc := hd.tendsto_cut hw hx
  have hpred := hx.tendsto_prediction_sub_smul hs hU (hr.trans_le hk) hk hc
  refine remove_slack fun d hd => ?_
  apply le_of_tendsto ((hpred.const_mul ((k : ℝ) ^ 3)).const_mul (((k : ℝ) / n) ^ ε))
  filter_upwards [hx.cut_prediction_bound hs hr hm hd] with j hj
  exact (h t ht _ (hx.admissible_cut j) (orbitCut_dependsOn hs j) _ hj n hn).bound k hk hk'

/-- The antipodal part of the moving comparison passes through the same
cutoffs and measures the same extension of the coefficient. -/
theorem IntegrableProbe.antipodal_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ d : ℝ} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (h : ∀ Y, Admissible p Y → DependsOn Y (box r : Set Site) → ∀ B,
      PredictionBound ε r t Y B → |L Y * w t - antipodal ν Δ p Y t| ≤ d * B)
    (hx : IntegrableProbe p X) (hs : DependsOn X (box r : Set Site))
    (hr : 0 < r) (hm : PredictionBound ε r t X M) :
    |integrableCoefficient L X * w t - antipodal ν Δ p X t| ≤ d * M := by
  have ht := (((hd.tendsto_cut hw hx).mul_const (w t)).sub (hx.tendsto_antipodal hν Δ t)).abs
  refine remove_slack fun u hu => le_of_tendsto ht ?_
  filter_upwards [hx.cut_prediction_bound hs hr hm hu] with j hj
  exact h _ (hx.admissible_cut j) (orbitCut_dependsOn hs j) _ hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
