module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.SecondBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Alignment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.PowerOrder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit

/-! The second harmonic on a plane of zero mean, continuity/resample.md,
line 138 and continuity/sphere.md, lines 62–64. The aligned comparison
bounds both signs of the source reading by the same vanishing upper bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Amplitude (alignedUpdate continuous_coordinate)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Aligned.second_le {hij : i ≠ j} (h : Aligned hij β μ ν) (hβ : 0 ≤ β) :
    (∫ σ, Length.harmonic i j 2 (σ 0).val ∂ν.toMeasure) ≤ Real.sqrt 2 * magnetization ν i := by
  let F (σ : SpinConfiguration N) := Length.harmonic i j 2 (σ 0).val
  let G (σ : SpinConfiguration N) := Real.sqrt 2 * (σ 0).val i
  have hf : Continuous F := (Length.continuous_harmonic i j 2).comp (continuous_spin N 0)
  have hg : Continuous G :=
    ((continuous_apply 0).comp (continuous_coordinate i)).const_mul _
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, F σ - G σ ∂ρ.toMeasure) =
        (∫ σ, F σ ∂ρ.toMeasure) - Real.sqrt 2 * magnetization ρ i := by
    rw [integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _)),magnetization_apply]
    unfold G
    rw [integral_const_mul]
  change (∫ σ, F σ ∂ν.toMeasure) ≤ _
  rw [← sub_nonpos,← he]
  refine h.retains.upper (fun σ => F σ - G σ) (hf.sub hg) 0 ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with D hD
  rw [he,sub_nonpos]
  exact alignedUpdate_second_le hij hβ μ D (Finset.singleton_subset_iff.mp hD)

theorem harmonic_two_zero (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : magnetization μ i = 0)
    (hj : magnetization μ j = 0) :
    (∫ σ, Length.harmonic i j 2 (σ 0).val ∂μ.toMeasure) = 0 := by
  obtain ⟨ν,h⟩ := exists_aligned hij he.2.1 he.1
  have hm := (h.plane_mean hN hβ he hi.ge hj).1.trans hi
  have hu : (∫ σ, ((sample i j σ)^2).re ∂ν.toMeasure) ≤ 0 := by
    have ht := h.second_le hβ.le
    rw [hm,mul_zero] at ht
    exact ht
  have hp := h.power_le hβ.le 2 1 (fun _ => zero_le_one) 1
  have hn := h.power_le hβ.le 2 1 (fun _ => zero_le_one) (-1)
  simp only [ContinuousMap.one_apply,one_mul,Circle.coe_one,Circle.coe_neg,neg_one_mul,
    Complex.neg_re,integral_neg] at hp hn
  exact le_antisymm (hp.trans hu) (neg_nonpos.mp (hn.trans hu))

theorem harmonic_two_rotate_zero (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : magnetization μ = 0)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    (∫ σ, Length.harmonic i j 2 (U (σ 0).val) ∂μ.toMeasure) = 0 := by
  have hz (k : Fin N) : magnetization (rotateLaw U μ) k = 0 := by
    rw [magnetization_rotate,hm,map_zero]
    rfl
  have h := harmonic_two_zero hij hN hβ (ergodic_rotate U he) (hz i) (hz j)
  have hc : Continuous (fun σ : SpinConfiguration N => Length.harmonic i j 2 (σ 0).val) :=
    (Length.continuous_harmonic i j 2).comp (continuous_spin N 0)
  rw [rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hc.aestronglyMeasurable] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
