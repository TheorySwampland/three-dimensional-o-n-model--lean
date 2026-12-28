module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Price

/-!
# Combining a single density moment and a weak-signal overlap estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

variable {Ω J : Type} [Fintype J] {S : Ω → Table I}

def dilate (a : ℝ) (S : Ω → Table I) : Ω → Table I := fun σ => a • S σ

theorem project_dilate (A : Frame I J) (S : Ω → Table I) (a : ℝ) :
    A.project (dilate a S) = dilate a (A.project S) := by
  funext x
  unfold Frame.project dilate
  rw [mulVec_smul]

omit [Fintype I] in
theorem attenuate_double (h : gain t * 2 = a) (S : Ω → Table I) :
    (fun σ => gain t • dilate 2 S σ) = dilate a S := by
  funext σ
  simp only [dilate,smul_smul,h]

theorem log_time (ha : 0 < a) (ha' : a < 2) :
    ∃ t, 0 < t ∧ gain t * 2 = a := by
  refine ⟨-Real.log (a/2),neg_pos.mpr (Real.log_neg (by positivity) (by linarith)),?_⟩
  rw [gain,neg_neg,Real.exp_log (by positivity)]
  ring

/-- The number of rows is independent of the original table dimension
as soon as the weak-signal overlap has a finite-rank approximation.
The conclusion allows the test to vary at every scale. -/
theorem fixed {p C D d : ℝ} (hp : 0 < p) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (ha' : a < 2) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ {I J : Type} [Fintype I] [Fintype J] {Ω : Type}
      [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
      [SecondCountableTopology Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {S : Ω → Table I} (A : Frame I J), Continuous S →
      Moment μ (dilate 2 S) p C → second μ (dilate a S) ≤ D →
      residual μ (dilate a S) (A.project (dilate a S)) ≤ e → Fit μ S (A.project S) d := by
  obtain ⟨t,ht,ht'⟩ := log_time (by norm_num : (0:ℝ) < 1) (by norm_num)
  obtain ⟨u,hu,hu'⟩ := log_time ha ha'
  let H := (16:ℝ)^p⁻¹
  have hH : 0 < H := by unfold H; positivity
  have hs : 16 ≤ H^p := by
    unfold H
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hp.ne',Real.rpow_one]
  obtain ⟨δ,hδ,hfit⟩ := propagate (zero_lt_one.trans_le hC) hH ht hu.le hd
  refine ⟨(δ^2/(D+1))^2,by positivity,?_⟩
  intro I J _ _ Ω _ _ _ _ _ μ _ S A hS hm hc hr
  have hb : Continuous (dilate 2 S) := hS.const_smul (2:ℝ)
  have hv : Continuous (dilate a S) := hS.const_smul a
  have h := hfit A hb.measurable (hm.cost hb.measurable hC hp hH hs)
  rw [project_dilate, attenuate_double hu', attenuate_double hu',
    attenuate_double ht', attenuate_double ht'] at h
  have he (U : Ω → Table I) : dilate 1 U = U := funext fun _ => one_smul _ _
  rw [he,he,← project_dilate] at h
  exact h (A.fit_of_residual hv hδ hD hc hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
