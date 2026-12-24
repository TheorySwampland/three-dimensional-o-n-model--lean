module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Overlap
import Mathlib.Tactic.Linarith

/-! The square norm of the prediction from a set of sites. It grows with the
set, its increments are the squared distances of the predictions, and sites
away from the frontier can be removed without changing the prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory CenterPlane
open Markov (given overlap)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {U V : Set Site} {S T : Finset Site}

theorem gain_eq_overlap (F : C(SpinConfiguration N, ℝ)) (U : Set Site) :
    gain ν F U = overlap ν U F F :=
  integral_congr_ae (.of_forall fun _ => sq _)

theorem gain_nonneg (F : SpinConfiguration N → ℝ) (U : Set Site) : 0 ≤ gain ν F U :=
  integral_nonneg fun _ => sq_nonneg _

/-- The increment of the square norm is the squared distance of the predictions. -/
theorem integral_given_sub_sq (hF : Continuous F) (h : U ⊆ V) :
    ∫ σ, (given ν V F σ - given ν U F σ) ^ 2 ∂ν.toMeasure = gain ν F V - gain ν F U := by
  have h1 := Markov.integral_gain_sq (μ := ν) h ⟨F, hF⟩
  rwa [← gain_eq_overlap, ← gain_eq_overlap] at h1

theorem gain_mono (hF : Continuous F) (h : U ⊆ V) : gain ν F U ≤ gain ν F V :=
  sub_nonneg.mp ((integral_nonneg fun _ => sq_nonneg _).trans_eq (integral_given_sub_sq hF h))

theorem gain_le (hF : Continuous F) (U : Set Site) :
    gain ν F U ≤ ∫ σ, F σ ^ 2 ∂ν.toMeasure := by
  let G : C(SpinConfiguration N, ℝ) := ⟨F, hF⟩
  have hG : MemLp F 2 ν.toMeasure := hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hP : MemLp (given ν U F) 2 ν.toMeasure := Markov.memLp_given ν U G
  have h1 : gain ν F U = ∫ σ, F σ * given ν U F σ ∂ν.toMeasure :=
    (gain_eq_overlap G U).trans (Markov.overlap_eq ν U G G)
  have h2 : 0 ≤ ∫ σ, (F σ - given ν U F σ) ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have h3 : ∫ σ, (F σ - given ν U F σ) ^ 2 ∂ν.toMeasure =
      ∫ σ, F σ ^ 2 ∂ν.toMeasure - 2 * ∫ σ, F σ * given ν U F σ ∂ν.toMeasure + gain ν F U := by
    have i1 : Integrable (fun σ => F σ ^ 2) ν.toMeasure := hG.integrable_sq
    have i2 : Integrable (fun σ => 2 * (F σ * given ν U F σ)) ν.toMeasure :=
      (hG.integrable_mul hP).const_mul 2
    have i3 : Integrable (fun σ => given ν U F σ ^ 2) ν.toMeasure := hP.integrable_sq
    have i4 : Integrable (fun σ => F σ ^ 2 - 2 * (F σ * given ν U F σ)) ν.toMeasure := i1.sub i2
    rw [gain, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i4 i3]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  linarith

/-- An exterior reading of a set is an exterior reading of its subsets. -/
theorem exterior_mono (h : T ⊆ S) (hd : DependsOn F ((S : Set Site)ᶜ)) :
    DependsOn F ((T : Set Site)ᶜ) :=
  hd.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h))

theorem integral_predict_sq (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) :
    ∫ σ, predict β ν S F σ ^ 2 ∂ν.toMeasure = gain ν F S :=
  integral_congr_ae ((predict_ae hg hF hd).mono fun σ h => by simp only [h])

theorem integral_predict_sub_sq (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) (h : T ⊆ S) :
    ∫ σ, (predict β ν S F σ - predict β ν T F σ) ^ 2 ∂ν.toMeasure =
      gain ν F S - gain ν F T := by
  rw [← integral_given_sub_sq hF (Finset.coe_subset.mpr h)]
  refine integral_congr_ae ?_
  filter_upwards [predict_ae hg hF hd, predict_ae hg hF (exterior_mono h hd)] with σ h1 h2
  rw [h1, h2]

/-- A smaller set which keeps the frontier predicts the same. -/
theorem predict_ae_of_frontier (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) (h : T ⊆ S) (hf : frontier S ⊆ T) :
    predict β ν T F =ᵐ[ν.toMeasure] predict β ν S F := by
  have hc := continuous_predict (β := β) (ν := ν) hF hd
  have hm : StronglyMeasurable[observed N T] (predict β ν S F) :=
    (measurable_observed hc.measurable ((dependsOn_predict β ν S F).mono
      (Finset.coe_subset.mpr hf))).stronglyMeasurable
  have hi : Integrable (predict β ν S F) ν.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ν.toMeasure[given ν S F | observed N T] =ᵐ[ν.toMeasure] given ν T F :=
    condExp_condExp_of_le (observed_mono (Finset.coe_subset.mpr h)) (observed_le N S)
  have h2 : ν.toMeasure[predict β ν S F | observed N T] =ᵐ[ν.toMeasure]
      ν.toMeasure[given ν S F | observed N T] := condExp_congr_ae (predict_ae hg hF hd)
  rw [condExp_of_stronglyMeasurable (observed_le N T) hm hi] at h2
  exact (predict_ae hg hF (exterior_mono h hd)).trans (h1.symm.trans h2.symm)

theorem gain_eq_of_frontier (hg : IsGibbsState β ν) (hF : Continuous F)
    (hd : DependsOn F ((S : Set Site)ᶜ)) (h : T ⊆ S) (hf : frontier S ⊆ T) :
    gain ν F T = gain ν F S := by
  rw [← integral_predict_sq hg hF hd, ← integral_predict_sq hg hF (exterior_mono h hd)]
  exact integral_congr_ae ((predict_ae_of_frontier hg hF hd h hf).mono fun σ h => by simp only [h])

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
