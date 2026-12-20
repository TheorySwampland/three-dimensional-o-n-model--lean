module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Subsequence
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Every nonlongitudinal spin direction has a nonzero fluctuation in
every field limit of an ordered state. A single fixed scalar probe works
for all such directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : Spin N} {μ : FieldLaw N} {R : ℕ → Scale}

theorem exists_unit_transverse (hN : 2 ≤ N.val) (e : Spin N) :
    ∃ b : SpinSpace N, ‖b‖ = 1 ∧ transverse e b = b := by
  have : Fact (Module.finrank ℝ (SpinSpace N) = (N.val-1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have he : e.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (N.val-1) he
  let i : Fin (N.val-1) := ⟨0,by omega⟩
  refine ⟨(B i).val,B.norm_eq_one i,?_⟩
  rw [transverse_apply,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).property,
    zero_smul,sub_zero]

theorem integral_subseq_zero {v : SpinSpace N} (ht : IsTranslationInvariant ν)
    (hv : magnetization ν = v)
    (h : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (g : SpinTest N) : (∫ ω, ω g ∂μ.toMeasure) = 0 := by
  have hh := (h.2 1 (fun _ => g)).2.2
  simp only [mixedMoment,Fin.prod_univ_one,integral_fluctuation_law_zero ht hv] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

theorem transverse_second_positive (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 ≤ β) (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hR : Tendsto R atTop atTop)
    (h : HasFieldLimit atTop (fun j => ν.map (fluctuation (m • e.val) (R j))) μ)
    {b : SpinSpace N} (hb : transverse e b ≠ 0)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) (hne : f ≠ 0) :
    0 < ∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure :=
  pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos (mul_pos hm (norm_pos_iff.mpr hb)))
    (gradientEnergy_pos hne)).trans_le (ward_laplace_lower ht hg hβ hmag hR h b f hf)) hβ

theorem ordered_limit_ne_zero (hN : 2 ≤ N.val) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hβ : 0 ≤ β) (hm : 0 < m) (hmag : magnetization ν = m • e.val)
    (hR : Tendsto R atTop atTop)
    (h : HasFieldLimit atTop (fun j => ν.map (fluctuation (m • e.val) (R j))) μ) :
    μ ≠ zeroLaw N := by
  obtain ⟨b,hb,he⟩ := exists_unit_transverse hN e
  have hn : transverse e b ≠ 0 := by rw [he,← norm_ne_zero_iff,hb]; norm_num
  have hp := transverse_second_positive ht hg hβ hm hmag hR h hn
    Critical.plateauBump.hasCompactSupport Critical.plateau_ne_zero
  intro hz
  have hz' : μ.toMeasure = Measure.dirac 0 := by rw [hz]; rfl
  rw [hz',integral_dirac] at hp
  simp at hp

theorem exists_nonzero_ordered_limit_subseq (hN : 2 ≤ N.val) (he : IsErgodicGibbsState β ν)
    (hβ : 0 < β) (hm : 0 < m) (hmag : magnetization ν = m • e.val) (hR : Tendsto R atTop atTop) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ μ ≠ zeroLaw N ∧
      HasFieldLimit atTop (fun j => ν.map (fluctuation (m • e.val) (R (k j)))) μ := by
  obtain ⟨k,μ,hk,hl⟩ := exists_fluctuation_limit_subseq he hβ hmag hR
  exact ⟨k,μ,hk,ordered_limit_ne_zero hN he.2.1 he.1 hβ.le hm hmag
    (hR.comp hk.tendsto_atTop) hl,hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
