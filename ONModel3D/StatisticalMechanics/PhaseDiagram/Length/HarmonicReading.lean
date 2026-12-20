module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Shorter
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Zonal

/-! Average the single-site circular identity of embedding/charge-axis.md
(1) over the stabilizer. This yields precisely the zonal inputs of
sphere.md (3), including the degenerate state in degree two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The coefficient is independent of the choice of plane in a given
state and degree. Only the real part is used. -/
def CircleMoments (β : ℝ) (i j : Fin N) : Prop :=
  ∀ ν : Family N β, 0 < radius ν → ∀ l : ℕ, 0 < l →
    ∃ (v : Spin N) (a : ℝ), magnetization ν.val = radius ν • v.val ∧ 0 < a ∧
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        (∫ σ, harmonic i j l (U (σ 0).val) ∂ν.val.toMeasure) = a * harmonic i j l (U v.val)

theorem reading_zonal (hij : i ≠ j) (l : ℕ) (ν : Family N β) :
    reading i (zonal i j l) ν =
      ∫ g : ↥(fixGroup i), (∫ σ, harmonic i j l (spinAction g.val (σ 0).val)
        ∂ν.val.toMeasure) ∂(uniformFix i).toMeasure := by
  rw [← integral_fixedAverage_origin i ν.val (continuous_harmonic i j l)]
  exact integral_congr_ae (ae_of_all _ fun σ => zonal_spin hij l (σ 0))

theorem CircleMoments.positive (hc : CircleMoments β i j) (hij : i ≠ j) {l : ℕ}
    (hl : 0 < l) : PositiveReading β i (zonal i j l) := by
  intro ν hr
  obtain ⟨v,a,hv,ha,he⟩ := hc ν hr l hl
  have hv' : coord i ν / radius ν = v.val i := by
    rw [coord,hv,PiLp.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hr.ne']
  refine ⟨a,ha,?_⟩
  rw [reading_zonal hij,hv',zonal_spin hij,fixedAverage,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => he (spinAction g.val))

theorem CircleMoments.high (hc : CircleMoments β i j) (hij : i ≠ j) : HighReadings β i := by
  intro L
  refine ⟨zonal i j (L+1),by rw [natDegree_zonal hij]; omega,zonal_one i j _,?_,
    hc.positive hij (Nat.succ_pos _)⟩
  intro Q hQ
  rw [natDegree_zonal hij] at hQ
  exact zonal_orthogonal hij Q hQ

theorem harmonic_two (i j : Fin N) (x : SpinSpace N) :
    harmonic i j 2 x = (x i)^2 - (x j)^2 := by
  simp [harmonic,sq]

theorem harmonic_two_zero {ν : Family N β} (hs : IsIsotropic ν.val)
    (i j : Fin N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    (∫ σ, harmonic i j 2 (U (σ 0).val) ∂ν.val.toMeasure) = 0 := by
  have h (V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (k : Fin N) :
      (∫ σ, (V (σ 0).val k)^2 ∂ν.val.toMeasure) = ∫ σ, ((σ 0).val k)^2 ∂ν.val.toMeasure := by
    have hw : Continuous fun σ : SpinConfiguration N => ((σ 0).val k)^2 :=
      (height_continuous k).pow 2
    have he := integral_map (μ := ν.val.toMeasure) (rotateConfig V).measurable.aemeasurable
      hw.aestronglyMeasurable
    rw [← ProbabilityMeasure.toMeasure_map,show ν.val.map (rotateConfig V) =
      ν.val from hs V] at he
    exact he.symm
  let S := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
  have hh (x : SpinSpace N) : S x i = x j := by
    change x (Equiv.swap j i i) = _
    rw [Equiv.swap_apply_right]
  have he := h S i
  simp only [hh] at he
  have hi (k : Fin N) : Integrable (fun σ => (U (σ 0).val k)^2) ν.val.toMeasure :=
    (((EuclideanSpace.proj k).continuous.comp (U.continuous.comp (continuous_spin N 0))).pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [harmonic_two]
  rw [integral_sub (hi i) (hi j),h,h,he,sub_self]

theorem CircleMoments.second_reading (hc : CircleMoments β i j) (hij : i ≠ j)
    (hn : 1 < N.val) (hz : ∀ ν : Family N β, radius ν = 0 → IsIsotropic ν.val) :
    SecondReading β i := by
  refine ⟨zonal i j 2,fun t _ => zonal_two hij hn t,hc.positive hij (by decide),?_⟩
  intro ν hr
  rw [reading_zonal hij]
  simp only [harmonic_two_zero (hz ν hr),integral_zero]

theorem classifies_of_circleMoments [CompactSpace (Family N β)] (hij : i ≠ j)
    (hn : 1 < N.val) (hβ : 0 < β) (hm : HasMarks β i j)
    (hc : CircleMoments β j i) (hz : ∀ ν : Family N β, radius ν = 0 → IsIsotropic ν.val) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) :=
  hm.classifies hij hn hβ (hc.second_reading hij.symm hn hz) (hc.high hij.symm)

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
