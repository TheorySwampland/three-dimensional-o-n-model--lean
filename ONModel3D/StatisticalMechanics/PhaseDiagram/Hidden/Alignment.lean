module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.MeanSquare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Neutral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.NeutralLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.FirstMoment

/-! Recover the chosen direction by neutralizing an observable with
a spatial average, embedding/charge-axis.md, lines 19–22. The original
state is ergodic. Its aligned replacement need only be stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {hij : i ≠ j} {β : ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Aligned.average_limit (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 ≤ magnetization μ i) (hj : magnetization μ j = 0) :
    ∃ A : ℕ → C(SpinConfiguration N,ℂ), (∀ n, IsAverage i j (A n)) ∧
      Tendsto (fun n => ∫ σ, ‖A n σ - (magnetization μ i : ℂ)‖^2 ∂μ.toMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ σ, ‖A n σ - (magnetization μ i : ℂ)‖^2 ∂ν.toMeasure) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ σ, ‖A n σ‖^2 ∂ν.toMeasure) atTop (𝓝 ((magnetization μ i)^2)) := by
  obtain ⟨A,hA,hlim⟩ := exists_average hij he
  simp only [hj,Complex.ofReal_zero,mul_zero,add_zero] at hlim
  have ha (n) : Measurable (fun σ => A n σ) := (A n).continuous.measurable
  have hb (n) (σ) : ‖A n σ‖ ≤ 1 := IsAverage.norm_le hij (hA n) σ
  have heq (n : ℕ) := h.integral_eq hN hβ (F := fun σ => ‖A n σ‖^2)
    ((A n).continuous.norm.pow 2) (hA n).invariant_sq
  have hv := (tendsto_integral_norm_sq_of_ae ha hb hlim).congr heq
  refine ⟨A,hA,tendsto_integral_norm_sub_sq_of_ae ha hb hlim,?_,hv⟩
  have hu := hv.sub_const ((magnetization μ i)^2)
  rw [sub_self] at hu
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
    (fun n => (hA n).square_sub_le h.stationary hi (h.first_le hβ.le)) hu

theorem Aligned.plane_mean (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 ≤ magnetization μ i) (hj : magnetization μ j = 0) :
    magnetization ν i = magnetization μ i ∧ magnetization ν j = 0 := by
  obtain ⟨A,hA,_,_,ht⟩ := h.average_limit hN hβ he hi hj
  have hsq := ge_of_tendsto ht (Eventually.of_forall fun n => (hA n).mean_sq_le h.stationary)
  have hle := h.first_le hβ.le
  have hs := pow_le_pow_left₀ hi hle 2
  have hz : (magnetization ν j)^2 = 0 := by linarith only [hsq,hs,sq_nonneg (magnetization ν j)]
  exact ⟨(sq_eq_sq₀ (hi.trans hle) hi).mp (by linarith only [hsq,hs,hz]),
    sq_eq_zero_iff.mp hz⟩

theorem Aligned.charged_eq (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 < magnetization μ i) (hj : magnetization μ j = 0)
    (l : ℕ) {F : SpinConfiguration N → ℂ} (hf : Continuous F)
    (hInv : ∀ A : C(SpinConfiguration N,ℂ), IsAverage i j A →
      Invariant i j (fun σ => (F σ * conj ((A σ)^l)).re)) :
    (∫ σ, (F σ).re ∂μ.toMeasure) = ∫ σ, (F σ).re ∂ν.toMeasure := by
  obtain ⟨A,hA,hμ,hν,_⟩ := h.average_limit hN hβ he hi.le hj
  have ha (n) : Measurable (fun σ => A n σ) := (A n).continuous.measurable
  have hb (n) (σ) : ‖A n σ‖ ≤ 1 := IsAverage.norm_le hij (hA n) σ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm (σ) := hB σ (Set.mem_univ _)
  apply mul_right_cancel₀ (pow_pos hi l).ne'
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_reading_neutral ha hb hf.measurable hm hμ l)
    (tendsto_reading_neutral ha hb hf.measurable hm hν l) ?_
  exact Eventually.of_forall fun n =>
    h.integral_eq hN hβ (continuous_neutral _ _ hf) (hInv (A n) (hA n))

theorem Aligned.projected_power (h : Aligned hij β μ ν) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 < magnetization μ i) (hj : magnetization μ j = 0)
    (l : ℕ) (H : C(Record i j,ℝ)) :
    (∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂μ.toMeasure) =
      ∫ σ, H (pr i j σ) * ((sample i j σ)^l).re ∂ν.toMeasure := by
  let F (σ : SpinConfiguration N) := (H (pr i j σ) : ℂ) * (sample i j σ)^l
  have hf : Continuous F := (Complex.continuous_ofReal.comp
    (H.continuous.comp (continuous_pr i j))).mul ((continuous_sample i j).pow l)
  have hInv (A : C(SpinConfiguration N,ℂ)) (hA : IsAverage i j A) :
      Invariant i j (fun σ => (F σ * conj ((A σ)^l)).re) := by
    intro σ τ hp a hστ
    have heq := hA.invariant_neutral l σ τ hp a hστ
    dsimp only [F]
    have hr (b : ℝ) (z : ℂ) : ((b:ℂ)*z).re = b*z.re := by simp
    rw [mul_assoc,mul_assoc,hr,hr,hp]
    exact congrArg (H (pr i j τ) * ·) heq
  simpa only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    h.charged_eq hN hβ he hi hj l hf hInv

theorem harmonic_lower (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 < magnetization μ i) (hj : magnetization μ j = 0)
    {l : ℕ} (hl : 0 < l) :
    (magnetization μ i)^(l^2) ≤ ∫ σ, Length.harmonic i j l (σ 0).val ∂μ.toMeasure := by
  obtain ⟨ν,h⟩ := exists_aligned hij he.2.1 he.1
  have heq := h.charged_eq hN hβ he hi hj l ((continuous_sample i j).pow l)
    (fun _ hA => hA.invariant_neutral l)
  exact (h.harmonic_lower hβ.le hi.le hl).trans_eq heq.symm

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
