module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Subset

/-! Relative time estimates in the units of the height experiment.
The second estimate permits arbitrary depletion at the far endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} {x y z : Site}

local notation "G" => freeGraph betaChi_pos.le Λ

open NearLeg (width width_pos)
variable {ρ : ℝ}

theorem powers (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (j k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D T Y : Finset ↥Λ} {o i},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Pristine ν q D → points D = block o (j+i) →
    T ⊆ D → Y ⊆ D → ∀ a : ↥Λ,
      (∑ b ∈ T, Marked.total (freeGraph betaChi_pos.le Λ) q a b
        (fun r => ENNReal.ofReal (Marked.unitTime Y (duration ν ρ i) r ^ k))) ≤
        ENNReal.ofReal (C * ∑ b ∈ D, response (freeGraph betaChi_pos.le Λ) q a b) := by
  obtain ⟨C,hC,he⟩ := near hν hρ hρ' k
  refine ⟨C * (((2:ℝ)^j)^3)^k,by positivity,?_⟩
  intro Λ q D T Y o i h0 hq hu h hb ht hy a
  have hd := duration_pos hν ρ i
  refine (subset hq hu hd a ht hy k).trans ((ENNReal.div_le_div_right
    (he h0 hq hu h hb a) _).trans ?_)
  rw [← ENNReal.ofReal_div_of_pos (pow_pos hd k)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hd k)]
  have hw := pow_le_pow_left₀ (duration_pos hν ρ (j+i)).le (duration_grow hν hρ i j) k
  rw [mul_pow] at hw
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC))
    (Finset.sum_nonneg (s := D) (fun b _ => response_nonneg (freeGraph betaChi_pos.le Λ)
      q a b))).trans_eq (by ring)

theorem far_sum (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D T : Finset ↥Λ} {o i},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Pristine ν q D → points D = block o i →
    (∀ b ∈ T, ∀ x ∈ D, (2:ℝ)^i ≤ dist b.val x.val) → ∀ a : ↥Λ,
      Trial.markMass (freeGraph betaChi_pos.le Λ) q a T D ≤
        C * T.card * width ν ρ i * ∑ x ∈ D, response (freeGraph betaChi_pos.le Λ) q a x := by
  obtain ⟨C,hC,hf⟩ := far hν hρ hρ'
  refine ⟨C/2,by positivity,?_⟩
  intro Λ q D T o i h0 hq hu h he ht a
  have hb := Finset.sum_le_sum (s := T) fun b hb => div_le_div_of_nonneg_right
    (hf h0 hq hu h he a b (ht b hb)) (by norm_num : (0:ℝ) ≤ 2)
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  simp only [Trial.markMass,← Finset.sum_div]
  rw [← Finset.sum_div] at hb
  exact hb.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
