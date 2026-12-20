module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cross

/-! Centered complex readings. Their variance is a double sum of block
covariances and controls correlation with any further reading, even
one supported on the same sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ+} (ν : ProbabilityMeasure (SpinConfiguration N))
  {F G : SpinConfiguration N → ℂ}

def centeredRead (F : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) : ℂ :=
  F σ - ∫ τ, F τ ∂ν.toMeasure

def readVariance (F : SpinConfiguration N → ℂ) : ℝ := meanSquare ν (centeredRead ν F)

theorem readVariance_nonneg (F : SpinConfiguration N → ℂ) : 0 ≤ readVariance ν F :=
  meanSquare_nonneg _ _

theorem cross_comm (F G : SpinConfiguration N → ℂ) : cross ν F G = cross ν G F := by
  simp only [cross,mul_comm]

theorem cross_sub_const (hf : Continuous F) (hg : Continuous G) (c : ℂ) :
    cross ν (fun σ => F σ - c) G = cross ν F G := by
  simp only [cross,sub_mul]
  rw [integral_sub ((show Continuous fun σ => F σ * G σ from hf.mul hg).integrable_of_hasCompactSupport
    (.of_compactSpace _))
    ((hg.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  ring

theorem cross_le_variance (hf : Continuous F) (hg : Continuous G) :
    ‖cross ν F G‖ ≤ 4 * Real.sqrt (readVariance ν F * meanSquare ν G) := by
  rw [← cross_sub_const ν hf hg (∫ σ, F σ ∂ν.toMeasure)]
  exact cross_le ν (hf.sub continuous_const) hg

theorem cross_conj (hf : Continuous F) :
    cross ν F (fun σ => conj (F σ)) = (readVariance ν F : ℂ) := by
  have hc : Continuous (centeredRead ν F) := hf.sub continuous_const
  have hz : (∫ σ, centeredRead ν F σ ∂ν.toMeasure) = 0 := by
    unfold centeredRead
    rw [integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
      integral_const,probReal_univ,one_smul,sub_self]
  have he : cross ν F (fun σ => conj (F σ)) =
      cross ν (centeredRead ν F) (fun σ => conj (centeredRead ν F σ)) := by
    rw [← cross_sub_const ν hf (show Continuous (fun σ => conj (F σ)) from hf.star)
      (∫ σ, F σ ∂ν.toMeasure)]
    rw [cross_comm,cross_comm ν (centeredRead ν F)]
    simp only [centeredRead,map_sub]
    exact (cross_sub_const ν (show Continuous (fun σ => conj (F σ)) from hf.star) hc _).symm
  rw [he,cross,hz,zero_mul,sub_zero]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal]
  rfl

theorem cross_sum_left {ι : Type} (S : Finset ι) (U : ι → SpinConfiguration N → ℂ)
    (hu : ∀ i, Continuous (U i)) (hg : Continuous G) :
    cross ν (fun σ => ∑ i ∈ S, U i σ) G = ∑ i ∈ S, cross ν (U i) G := by
  simp only [cross,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous fun σ => U i σ * G σ from (hu i).mul hg).integrable_of_hasCompactSupport
      (.of_compactSpace _)),
    integral_finsetSum _ (fun i _ => (hu i).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Finset.sum_mul,Finset.sum_sub_distrib]

theorem readVariance_sum_le {ι : Type} (S : Finset ι) (U : ι → SpinConfiguration N → ℂ)
    (hu : ∀ i, Continuous (U i)) :
    readVariance ν (fun σ => ∑ i ∈ S, U i σ) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖cross ν (U i) (fun σ => conj (U j σ))‖ := by
  let X (σ) := ∑ i ∈ S, U i σ
  have hx : Continuous X := continuous_finsetSum _ fun i _ => hu i
  have he : readVariance ν X = ‖cross ν X (fun σ => conj (X σ))‖ := by
    rw [cross_conj ν hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (readVariance_nonneg ν X)]
  change readVariance ν X ≤ _
  rw [he,cross_sum_left ν S U hu (show Continuous (fun σ => conj (X σ)) from hx.star)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [cross_comm]
  simp only [X,map_sum]
  rw [cross_sum_left ν S (fun j σ => conj (U j σ)) (fun j => (hu j).star) (hu i)]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => congrArg norm
    (cross_comm ν _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
