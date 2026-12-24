module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean ergodic theorem for averages over boxes. In an ergodic state the
average of the translates of any integrable function converges to its mean, in the
first moment. Continuous functions come first, through a translation invariant
approximation, and they are dense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory StatMech.FrontierA
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The average of the translates of a function over a box. -/
def boxAverage (r : ℕ) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  (∑ x ∈ box r, F (shift x σ)) / (box r).card

theorem box_card_pos (r : ℕ) : (0:ℝ) < (box r).card := by
  rw [Pressure.box_card]
  positivity

/-- A translation changes the average of a bounded function little. -/
theorem eventually_boxAverage_shift {F : SpinConfiguration N → ℝ} {B : ℝ} (hB : ∀ σ, |F σ| ≤ B)
    (z : Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ σ, |boxAverage r F (shift z σ) - boxAverage r F σ| ≤ ε := by
  have hB0 (σ : SpinConfiguration N) : 0 ≤ B := (abs_nonneg _).trans (hB σ)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, |z i| ≤ k :=
    ⟨∑ i, (z i).natAbs, fun i => by
      have h := Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h⟩
  have h1 : Tendsto (fun r : ℕ => 1 - (1 - 2 * (k:ℝ) / (2 * r + 1)) ^ 3) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℕ => 2 * (k:ℝ) / (2 * r + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    simpa using ((h.const_sub 1).pow 3).const_sub 1
  have h2 : Tendsto (fun r : ℕ => 2 * |B| * (1 - (1 - 2 * (k:ℝ) / (2 * r + 1)) ^ 3)) atTop (𝓝 0) := by
    simpa using h1.const_mul (2 * |B|)
  filter_upwards [eventually_ge_atTop k, h2.eventually_le_const hε] with r hr he σ
  refine le_trans ?_ he
  have hc := box_card_pos r
  let g (y : Site) : ℝ := F (shift y σ)
  have e1 : ∑ x ∈ box r, F (shift x (shift z σ)) = ∑ y ∈ (box r).map (addLeftEmbedding z), g y := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => congrArg F ?_
    funext y
    simp [shift, add_assoc]
  let A := box r
  let A' := (box r).map (addLeftEmbedding z)
  have hsub1 : box (r - k) ⊆ A := fun x hx => by
    rw [Pressure.box_mem_iff] at hx ⊢
    intro j
    have := hx j
    omega
  have hsub2 : box (r - k) ⊆ A' := fun x hx => by
    rw [Finset.mem_map]
    refine ⟨x - z, ?_, by simp [addLeftEmbedding]⟩
    rw [Pressure.box_mem_iff] at hx ⊢
    intro j
    have h3 := hx j
    have h4 := abs_le.mp (hk j)
    rw [Pi.sub_apply]
    omega
  have hcard : A'.card = A.card := Finset.card_map _
  have hpart (S : Finset Site) (hS : box (r - k) ⊆ S) (hSc : S.card = A.card) :
      |∑ y ∈ S, g y - ∑ y ∈ box (r - k), g y| ≤ |B| * ((A.card : ℝ) - (box (r - k)).card) := by
    rw [← Finset.sum_sdiff hS, add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ |B| fun y _ => (hB _).trans (le_abs_self B)).trans_eq ?_
    rw [nsmul_eq_mul, mul_comm, Finset.card_sdiff_of_subset hS, Nat.cast_sub (Finset.card_le_card hS), hSc]
  rw [boxAverage, boxAverage, ← sub_div, e1, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  have h5 := abs_sub_le (∑ y ∈ A', g y) (∑ y ∈ box (r - k), g y) (∑ y ∈ A, g y)
  have h6 := hpart A' hsub2 hcard
  have h7 := hpart A hsub1 rfl
  rw [abs_sub_comm] at h7
  refine h5.trans ((add_le_add h6 h7).trans_eq ?_)
  have h8 : ((box (r - k)).card : ℝ) = (1 - 2 * (k:ℝ) / (2 * r + 1)) ^ 3 * (box r).card := by
    rw [Pressure.box_card, Pressure.box_card]
    push_cast [Nat.cast_sub hr]
    have : (2 * (r:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [h8]
  ring

/-- Averages do not increase the distance to a constant in the first moment. -/
theorem integral_boxAverage_le (ht : IsTranslationInvariant ν) (r : ℕ)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) (c : ℝ) :
    Integrable (boxAverage r F) ν.toMeasure ∧
      ∫ σ, |boxAverage r F σ - c| ∂ν.toMeasure ≤ ∫ σ, |F σ - c| ∂ν.toMeasure := by
  have hc := box_card_pos r
  have hi (x : Site) : Integrable (fun σ => F (shift x σ)) ν.toMeasure :=
    (ht x).integrable_comp_of_integrable hF
  have h1 : Integrable (boxAverage r F) ν.toMeasure :=
    (integrable_finsetSum _ fun x _ => hi x).div_const _
  refine ⟨h1, ?_⟩
  have h2 (σ : SpinConfiguration N) : |boxAverage r F σ - c| ≤
      (∑ x ∈ box r, |F (shift x σ) - c|) / (box r).card := by
    have : boxAverage r F σ - c = (∑ x ∈ box r, (F (shift x σ) - c)) / (box r).card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hc.ne']
      rfl
    rw [this, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le
  have hi' (x : Site) : Integrable (fun σ => |F (shift x σ) - c|) ν.toMeasure :=
    ((hi x).sub (integrable_const c)).abs
  have hs : Integrable (fun σ => (∑ x ∈ box r, |F (shift x σ) - c|) / (box r).card) ν.toMeasure :=
    (integrable_finsetSum _ fun x _ => hi' x).div_const _
  refine (integral_mono (h1.sub (integrable_const c)).abs hs h2).trans_eq ?_
  have h3 (x : Site) : ∫ σ, |F (shift x σ) - c| ∂ν.toMeasure = ∫ σ, |F σ - c| ∂ν.toMeasure := by
    have hx : ν.toMeasure.map (shift x) = ν.toMeasure := (ht x).map_eq
    have hm : AEStronglyMeasurable (fun σ => |F σ - c|) (ν.toMeasure.map (shift x)) := by
      rw [hx]
      exact (hF.sub (integrable_const c)).abs.aestronglyMeasurable
    have := integral_map (μ := ν.toMeasure) (continuous_shift x).measurable.aemeasurable hm
    rw [hx] at this
    exact this.symm
  rw [integral_div, integral_finsetSum _ fun x _ => hi' x, Finset.sum_congr rfl fun x _ => h3 x,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

/-- The mean ergodic theorem for continuous functions. -/
theorem tendsto_boxAverage_continuous (ht : IsTranslationInvariant ν)
    (he : ∀ A : Set (SpinConfiguration N), MeasurableSet A →
      (∀ x, ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ A ↔ σ ∈ A) → ν.toMeasure A = 0 ∨ ν.toMeasure A = 1)
    (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun r : ℕ => ∫ σ, |boxAverage r F σ - ∫ τ, F τ ∂ν.toMeasure| ∂ν.toMeasure)
      atTop (𝓝 0) := by
  have hint (G : C(SpinConfiguration N, ℝ)) : Integrable G ν.toMeasure :=
    G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let S : Set C(SpinConfiguration N, ℝ) :=
    {G | ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ σ, |boxAverage r G σ - boxAverage r F σ| ≤ ε}
  let A := readingTests F ∩ S
  have hF : F ∈ A := ⟨⟨F.norm_coe_le_norm, fun _ _ => rfl⟩, fun ε hε => .of_forall fun r σ => by
    rw [sub_self, abs_zero]
    exact hε.le⟩
  have hconv : Convex ℝ S := by
    intro G hG H hH u v hu hv huv ε hε
    filter_upwards [hG ε hε, hH ε hε] with r hg hh σ
    have e1 : boxAverage r (u • G + v • H : C(SpinConfiguration N, ℝ)) σ - boxAverage r F σ =
        u * (boxAverage r G σ - boxAverage r F σ) + v * (boxAverage r H σ - boxAverage r F σ) := by
      simp only [boxAverage, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
      linear_combination (∑ x ∈ box r, F (shift x σ)) / (box r).card * huv
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hg σ) hu)
      (mul_le_mul_of_nonneg_left (hh σ) hv)).trans_eq (by rw [← add_mul, huv, one_mul])
  have hs (z : Site) (G : C(SpinConfiguration N, ℝ)) (hG : G ∈ A) :
      G.comp ⟨_, continuous_shift z⟩ ∈ A := by
    refine ⟨shift_readingTest z hG.1, fun ε hε => ?_⟩
    filter_upwards [hG.2 (ε/2) (half_pos hε),
      eventually_boxAverage_shift (F := F) F.norm_coe_le_norm z (half_pos hε)] with r h1 h2 σ
    have e1 : boxAverage r (G.comp ⟨_, continuous_shift z⟩) σ = boxAverage r G (shift z σ) := by
      unfold boxAverage
      refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
      change G (shift z (shift x σ)) = G (shift x (shift z σ))
      apply congrArg G
      funext y
      simp only [shift, add_left_comm x z]
    rw [e1]
    exact (abs_sub_le _ _ _).trans
      ((add_le_add (h1 (shift z σ)) (h2 σ)).trans_eq (add_halves ε))
  obtain ⟨g, G, hg, hG, hi, hl⟩ := exists_invariant_approximation ht
    ((convex_readingTests F).inter hconv) ⟨F, hF⟩ hs
  obtain ⟨c, hc⟩ : ∃ c, ∀ᵐ σ ∂ν.toMeasure, g σ = c := by
    refine exists_eventuallyEq_const_of_forall_separating (f := g) MeasurableSet ?_
    intro B hB
    have h (x) : ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ g ⁻¹' B ↔ σ ∈ g ⁻¹' B := by
      filter_upwards [hi x] with σ hσ
      simp only [Set.mem_preimage, hσ]
    rcases he (g ⁻¹' B) (hg hB) h with h0 | h1
    · refine .inr (ae_iff.mpr ?_)
      simp only [not_not]
      exact h0
    · refine .inl (ae_iff.mpr ?_)
      change ν.toMeasure (g ⁻¹' B)ᶜ = 0
      rw [prob_compl_eq_one_sub (hg hB), h1, tsub_self]
  have hu : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => G n σ) atTop (𝓝 c) := by
    filter_upwards [hl, hc] with σ hσ heq
    rwa [heq] at hσ
  have hm : ∫ τ, F τ ∂ν.toMeasure = c := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := ν.toMeasure)
      (f := fun _ => c) (fun _ => ‖F‖) (fun n => (G n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (hG n).1.1) hu
    rw [integral_const, probReal_univ, one_smul] at h1
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (.of_forall fun n => ((hG n).1.2 ν ht).symm)) h1
  have hd : Tendsto (fun n => ∫ σ, |G n σ - c| ∂ν.toMeasure) atTop (𝓝 0) := by
    have hlimit : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun n => |G n σ - c|) atTop (𝓝 0) := by
      filter_upwards [hu] with σ hσ
      simpa only [sub_self, abs_zero] using (hσ.sub_const c).abs
    have hbound (n : ℕ) : ∀ᵐ σ ∂ν.toMeasure, ‖|G n σ - c|‖ ≤ ‖F‖ + ‖c‖ := by
      filter_upwards with σ
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add_left ((hG n).1.1 σ) _)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := ν.toMeasure) (F := fun n σ => |G n σ - c|) (f := fun _ => 0)
      (fun _ => ‖F‖ + ‖c‖)
      (fun n => ((G n).continuous.sub continuous_const).abs.aestronglyMeasurable)
      (integrable_const _) hbound hlimit
  rw [hm, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [(hG n).2 (ε/2) (half_pos hε)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  obtain ⟨i1, h1⟩ := integral_boxAverage_le ht r (hint (G n)) c
  have i2 := (integral_boxAverage_le ht r (hint F) c).1
  have i3 : Integrable (fun σ => |boxAverage r (G n) σ - c|) ν.toMeasure :=
    (i1.sub (integrable_const c)).abs
  have h2 : ∫ σ, |boxAverage r F σ - c| ∂ν.toMeasure ≤
      ∫ σ, (ε/2 + |boxAverage r (G n) σ - c|) ∂ν.toMeasure := by
    refine integral_mono (i2.sub (integrable_const c)).abs ((integrable_const _).add i3) fun σ => ?_
    refine (abs_sub_le _ (boxAverage r (G n) σ) _).trans (add_le_add ?_ le_rfl)
    rw [abs_sub_comm]
    exact hr σ
  rw [integral_add (integrable_const _) i3, integral_const, probReal_univ, one_smul] at h2
  linarith

/-- The mean ergodic theorem for integrable functions. -/
theorem tendsto_boxAverage (ht : IsTranslationInvariant ν)
    (he : ∀ A : Set (SpinConfiguration N), MeasurableSet A →
      (∀ x, ∀ᵐ σ ∂ν.toMeasure, shift x σ ∈ A ↔ σ ∈ A) → ν.toMeasure A = 0 ∨ ν.toMeasure A = 1)
    {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) :
    Tendsto (fun r : ℕ => ∫ σ, |boxAverage r F σ - ∫ τ, F τ ∂ν.toMeasure| ∂ν.toMeasure)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hgi⟩ := hF.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by positivity)
  let G : C(SpinConfiguration N, ℝ) := g.toContinuousMap
  have h1 := (tendsto_boxAverage_continuous ht he G).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  filter_upwards [h1] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  let H (σ : SpinConfiguration N) := F σ - g σ
  have hH : Integrable H ν.toMeasure := hF.sub hgi
  have hH1 : ∫ σ, |H σ| ∂ν.toMeasure ≤ ε / 4 := hg
  obtain ⟨i1, h2⟩ := integral_boxAverage_le ht r hH 0
  simp only [sub_zero] at h2
  have i2 := (integral_boxAverage_le ht r hgi 0).1
  have i3 := (integral_boxAverage_le ht r hF 0).1
  have h3 : |∫ τ, g τ ∂ν.toMeasure - ∫ τ, F τ ∂ν.toMeasure| ≤ ε / 4 := by
    rw [abs_sub_comm, ← integral_sub hF hgi]
    exact (abs_integral_le_integral_abs).trans hH1
  have i4 : Integrable (fun σ => |boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure|) ν.toMeasure :=
    (i2.sub (integrable_const _)).abs
  have h4 (σ : SpinConfiguration N) : |boxAverage r F σ - ∫ τ, F τ ∂ν.toMeasure| ≤
      |boxAverage r H σ| + |boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure| + ε / 4 := by
    have e1 : boxAverage r F σ = boxAverage r H σ + boxAverage r g σ := by
      simp only [boxAverage, H]
      rw [← add_div, ← Finset.sum_add_distrib]
      simp only [sub_add_cancel]
    rw [e1]
    have a1 := abs_add_le (boxAverage r H σ) (boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure)
    have a2 := abs_add_le (boxAverage r H σ + (boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure))
      (∫ τ, g τ ∂ν.toMeasure - ∫ τ, F τ ∂ν.toMeasure)
    have a3 : boxAverage r H σ + boxAverage r g σ - ∫ τ, F τ ∂ν.toMeasure =
      boxAverage r H σ + (boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure) +
        (∫ τ, g τ ∂ν.toMeasure - ∫ τ, F τ ∂ν.toMeasure) := by ring
    rw [a3]
    linarith
  have h5 : ∫ σ, |boxAverage r F σ - ∫ τ, F τ ∂ν.toMeasure| ∂ν.toMeasure ≤
      ∫ σ, (|boxAverage r H σ| + |boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure| + ε / 4) ∂ν.toMeasure :=
    integral_mono (i3.sub (integrable_const _)).abs
      ((i1.abs.add i4).add (integrable_const (ε / 4))) h4
  rw [integral_add (by exact i1.abs.add i4) (integrable_const _), integral_add i1.abs i4,
    integral_const, probReal_univ, one_smul] at h5
  have h6 : ∫ σ, |boxAverage r g σ - ∫ τ, g τ ∂ν.toMeasure| ∂ν.toMeasure < ε / 4 := hr
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
