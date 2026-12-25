module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Report

/-! The statements on binary reports used in the closing step of the fourth-order deficit:
the posterior law, the budget of the products of two responses, and the first order dual
estimate. See section 二 of research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {q : V → Ω → ℝ} {F G : Ω → ℝ}

theorem Signal.regular (hq : Signal q) (μ : Measure Ω) : Regular q μ :=
  ⟨fun x => (hq.measurable x).aestronglyMeasurable, hq.bounded⟩

theorem Tame.memLp [IsFiniteMeasure μ] (hF : Tame F) (p : ENNReal) : MemLp F p μ := by
  obtain ⟨hF, B, hB⟩ := hF
  exact MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)

theorem Tame.integrable [IsFiniteMeasure μ] (hF : Tame F) : Integrable F μ :=
  (hF.memLp 1).integrable le_rfl

theorem Tame.mul (hF : Tame F) (hG : Tame G) : Tame fun ω => F ω * G ω := by
  obtain ⟨hF, B, hB⟩ := hF
  obtain ⟨hG, C, hC⟩ := hG
  exact ⟨hF.mul hG, B * C, fun ω => (abs_mul _ _).trans_le
    (mul_le_mul (hB ω) (hC ω) (abs_nonneg _) ((abs_nonneg _).trans (hB ω)))⟩

theorem posterior_holds : Posterior := fun {_ _} _ {_} P q μ _ hq F hF => by
  have hq' := hq.regular μ
  refine ⟨?_, fun k ξ => P.cond_posterior hq' hF.integrable k ξ⟩
  rw [P.total_eq hq' _ fun _ => true, P.cond_posterior hq' hF.integrable]
  simp [Protocol.mass_zero, Protocol.like_zero]

theorem budget_holds : Budget := fun {_ _} _ {K} P q μ _ hq F G hF hG h he => by
  have hq' := hq.regular μ
  have h1 := P.budget hq' hF.integrable hG.integrable (hF.mul hG).integrable (Nat.zero_le K)
    le_rfl h he fun _ => true
  rw [P.cov_zero hq' hF.integrable hG.integrable (hF.mul hG).integrable] at h1
  rw [Protocol.mean, P.total_eq hq' _ fun _ => true]
  simpa [link] using h1

theorem mass_holds : Mass := fun {_ _} _ _ {_} P q μ _ hq hc F hF κ hκ => by
  have hq' := hq.regular μ
  have h1 := P.dual_mass (k := 0) (A := univ) (F := F) (κ := κ) hq'
    ⟨fun x _ y _ k ξ => hc k x y ξ, fun x _ i ξ => hc i.val x (P.site i) ξ⟩
    (fun _ _ => Nat.zero_le _) (fun x _ => hκ x) (fun ξ => (hF ξ).memLp 2) fun _ => true
  have hi (x y) : P.cov q μ 0 (q x) (q y) (fun _ => true) = link μ (q x) (q y) :=
    P.cov_zero hq' (hq'.integrable x) (hq'.integrable y)
      (hq'.integrable_mul y (hq'.integrable x)) _
  simp only [hi, ← P.total_eq hq'] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
