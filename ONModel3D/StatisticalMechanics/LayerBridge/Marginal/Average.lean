module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Observe
import Mathlib.MeasureTheory.Integral.Prod

/-! Average out the unobserved angles and sites of the product prior,
os/vector/patch.md, lines 58–67 and continuity/last-axis.md, lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open MeasureTheory LeeYang PhaseDiagram Capacity
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {I : Type} [Fintype I] {N : ℕ+} {a j : Fin N} {W : (I → Spin N) → ℝ}

private theorem exists_full_average (haj : a ≠ j) (hW : Continuous W) :
    ∃ G : (I → Spin N) → ℝ, Continuous G ∧ Observed a j Finset.univ G ∧
      ∀ F : (I → Spin N) → ℝ, Continuous F → Observed a j Finset.univ F →
        (∫ σ, F σ * G σ ∂prior I N) = ∫ σ, F σ * W σ ∂prior I N := by
  let R (σ : I → Spin N) (i : I) := Charge.spinProj a j (σ i)
  have hr : Continuous R := continuous_pi fun i =>
    (Charge.continuous_spinProj a j).comp (continuous_apply i)
  let L (u : I → Charge.Disc a j) := ∫ z, W (Charge.joined I haj (u,z)) ∂XY.product I
  have hl : Continuous L := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support
      (f := fun u z => W (Charge.joined I haj (u,z))) isCompact_univ
      (hW.comp (Charge.continuous_joined I haj)).continuousOn
      (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  refine ⟨L ∘ R, hl.comp hr, fun σ τ he =>
    congrArg L (funext fun i => he i (Finset.mem_univ i)), ?_⟩
  intro F hF ho
  refine (Charge.integral_joined I haj (hF.fun_mul (hl.comp hr))).trans
    (Eq.trans ?_ (Charge.integral_joined I haj (hF.fun_mul hW)).symm)
  apply integral_congr_ae
  filter_upwards with u
  have hre (z : I → Circle) : R (Charge.joined I haj (u,z)) = u :=
    funext fun i => Charge.spinProj_joinSpin haj (u i) (z i)
  have hfe (z : I → Circle) : F (Charge.joined I haj (u,z)) = F (Charge.joined I haj (u,1)) :=
    ho _ _ fun i _ => (congrFun (hre z) i).trans (congrFun (hre 1) i).symm
  simp only [Function.comp_apply, hre, hfe, integral_const_mul]
  simp [L]

variable [DecidableEq I]

omit [Fintype I] in
private theorem continuous_splice (S : Finset I) :
    Continuous (fun p : (I → Spin N) × (I → Spin N) => splice S p.2 p.1) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simp only [splice, ite_eq_left hi]
    exact (continuous_apply i).comp continuous_fst
  · simp only [splice, ite_eq_right hi]
    exact (continuous_apply i).comp continuous_snd

private theorem integral_splice (S : Finset I) (hW : Continuous W) :
    (∫ σ, ∫ τ, W (splice S τ σ) ∂prior I N ∂prior I N) = ∫ σ, W σ ∂prior I N := by
  have hp : MeasurePreserving (fun p : (I → Spin N) × (I → Spin N) => splice S p.2 p.1)
      ((prior I N).prod (prior I N)) (prior I N) :=
    measurePreserving_snd.comp (splice_preserving S)
  refine Eq.trans ?_ ((integral_map hp.aemeasurable hW.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ σ, W σ ∂μ) hp.map_eq))
  exact (integral_prod _ ((hW.comp (continuous_splice S)).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

theorem exists_average (haj : a ≠ j) (S : Finset I) (hW : Continuous W) :
    ∃ V : (I → Spin N) → ℝ, Continuous V ∧ Observed a j S V ∧
      ∀ F : (I → Spin N) → ℝ, Continuous F → Observed a j S F →
        (∫ σ, F σ * V σ ∂prior I N) = ∫ σ, F σ * W σ ∂prior I N := by
  obtain ⟨G, hG, hdep, he⟩ := exists_full_average haj hW
  let V (σ : I → Spin N) := ∫ τ, G (splice S τ σ) ∂prior I N
  refine ⟨V, ?_, ?_, ?_⟩
  · exact continuousOn_univ.mp
      (continuousOn_integral_of_compact_support (f := fun σ τ => G (splice S τ σ))
        isCompact_univ (hG.comp (continuous_splice S)).continuousOn
        (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  · intro σ τ h
    refine integral_congr_ae (ae_of_all _ fun ζ => hdep _ _ fun i _ => ?_)
    by_cases hi : i ∈ S
    · simpa only [splice, ite_eq_left hi] using h i hi
    · simp [splice, hi]
  · intro F hF ho
    refine Eq.trans ?_ (he F hF (ho.mono (Finset.subset_univ _)))
    refine Eq.trans ?_ (integral_splice S (hF.fun_mul hG))
    have hf (σ τ : I → Spin N) : F (splice S τ σ) = F σ :=
      ho _ _ fun i hi => by simp only [splice, ite_eq_left hi]
    simp only [V, hf, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
