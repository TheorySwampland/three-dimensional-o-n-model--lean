module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Transfer
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Approximate
import Mathlib.Tactic.Linarith

/-! Relative entropy of the Gibbs row against a measurable reference
density, os/vector/bridge.md, lines 61 and 97–118. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory

theorem integrable_log_density {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {q : X → ℝ} (hq : Measurable q) {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x, q x ∈ Set.Icc c C) : Integrable (fun x => Real.log (q x)) ρ := by
  refine Integrable.of_bound hq.log.aestronglyMeasurable
    (max (-Real.log c) (Real.log C)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le.mp (le_max_left _ _)).trans (Real.log_le_log hc (hb x).1),
    (Real.log_le_log (hc.trans_le (hb x).1) (hb x).2).trans (le_max_right _ _)⟩

variable {N : ℕ+} {β E : ℝ} {B : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integrable_log_windowDensity (β : ℝ) (B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (ρ : Measure (Pattern N B))
    [IsFiniteMeasure ρ] :
    Integrable (fun x => Real.log (windowDensity N B (β, μ) x)) ρ :=
  ((windowDensity N B (β, μ)).continuous.log fun x =>
    (windowDensity_pos β μ x).ne').integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_rowLaw_measurable (B : Finset Site) (hg : IsGibbsState β μ)
    {F : Pattern N B → ℝ} (hF : Measurable F) :
    (∫ x, F x ∂(rowLaw B μ).toMeasure) =
      ∫ x, F x * windowDensity N B (β, μ) x ∂reference N B := by
  have hr : Measurable (fun σ : SpinConfiguration N => fun i : ↥B => σ i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (integral_map hr.aemeasurable hF.aestronglyMeasurable).trans
    (integral_window (resamplesWindow_of_gibbs hg B) hF)

theorem entropy_le_of_testBound (hg : IsGibbsState β μ) (h : Patch.TestBound B μ ν E)
    {q : Pattern N B → ℝ} (hq : Measurable q) {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x, q x ∈ Set.Icc c C) (hm : ∀ F : C(Pattern N B, ℝ),
      (∫ x, F x ∂(rowLaw B ν).toMeasure) = ∫ x, F x * q x ∂reference N B) :
    (∫ x, Real.log (windowDensity N B (β, μ) x) - Real.log (q x) ∂(rowLaw B μ).toMeasure) ≤ E := by
  let p := windowDensity N B (β, μ)
  have hp (x) : 0 < p x := windowDensity_pos β μ x
  have : Nonempty (Pattern N B) := nonempty_of_isProbabilityMeasure (reference N B)
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty p.continuous.continuousOn
  rw [integral_rowLaw_measurable B hg (F := fun x => Real.log (p x) - Real.log (q x))
    (p.continuous.measurable.log.sub hq.log)]
  refine Patch.entropy_le_of_tests (reference N B) p.continuous.measurable hq
    (lt_min hc (hp y)) (C := max C ‖p‖) ?_ ?_
    (integral_windowDensity_one (resamplesWindow_of_gibbs hg B)) ?_
  · intro x
    exact ⟨(min_le_right _ _).trans (hy (Set.mem_univ x)),
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (p.norm_coe_le_norm x))).trans
        (le_max_right _ _)⟩
  · exact fun x => ⟨(min_le_left _ _).trans (hb x).1, (hb x).2.trans (le_max_left _ _)⟩
  · intro H
    let F : C(Pattern N B, ℝ) := ⟨fun x => Real.exp (H x), H.continuous.rexp⟩
    have hi := (integral_rowLaw B μ H).symm.trans (integral_rowLaw_marginal B hg H)
    have hj := (integral_rowLaw B ν F).symm.trans (hm F)
    simp only [F, ContinuousMap.coe_mk] at hj
    have he := h (observe H) (observe H).continuous
      (fun _ _ ht => congrArg H (funext fun i => ht i.val i.property))
    rw [← hi, ← hj]
    exact he

theorem entropy_nonneg_of_density (hg : IsGibbsState β μ)
    {q : Pattern N B → ℝ} (hq : Measurable q) {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x, q x ∈ Set.Icc c C) (hm : ∀ F : C(Pattern N B, ℝ),
      (∫ x, F x ∂(rowLaw B ν).toMeasure) = ∫ x, F x * q x ∂reference N B) :
    0 ≤ ∫ x, Real.log (windowDensity N B (β, μ) x) - Real.log (q x) ∂(rowLaw B μ).toMeasure := by
  let p := windowDensity N B (β, μ)
  have hp (x) : 0 < p x := windowDensity_pos β μ x
  have hq' (x) : 0 < q x := hc.trans_le (hb x).1
  have ip : Integrable p (reference N B) :=
    p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have iq : Integrable q (reference N B) := Integrable.of_bound hq.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_pos (hq' x)]; exact (hb x).2)
  have hq1 : (∫ x, q x ∂reference N B) = 1 := by simpa using (hm 1).symm
  have ih := (integrable_log_windowDensity β B μ (reference N B)).sub'
    (integrable_log_density (reference N B) hq hc hb)
  rw [integral_rowLaw_measurable B hg (F := fun x => Real.log (p x) - Real.log (q x))
    (p.continuous.measurable.log.sub hq.log)]
  calc
    0 = ∫ x, p x - q x ∂reference N B := by
      rw [integral_sub ip iq, hq1, show (∫ x, p x ∂reference N B) = 1 from
        integral_windowDensity_one (resamplesWindow_of_gibbs hg B), sub_self]
    _ ≤ _ := by
      refine integral_mono (ip.sub' iq) (ih.mul_bdd p.continuous.aestronglyMeasurable
        (ae_of_all _ p.norm_coe_le_norm)) (fun x => ?_)
      have h := Real.log_le_sub_one_of_pos (div_pos (hq' x) (hp x))
      rw [Real.log_div (hq' x).ne' (hp x).ne', le_sub_iff_add_le, le_div_iff₀ (hp x)] at h
      change p x - q x ≤ (Real.log (p x) - Real.log (q x)) * p x
      linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
