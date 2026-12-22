module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! The two opposite poles and transverse width in the first crossing estimate. Only the outer scale must be a record. The finite volume can be further enlarged for the later stages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open MeasureTheory Filter Bridge Threshold Budget
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D N : ℕ}

theorem pole_box (D R : ℕ) :
    -pole D R - 0 ∈ box (D*R) ∧ pole D R - 0 ∈ box (D*R) := by
  simp only [sub_zero,box_mem_iff,pole,Pi.neg_apply,Pi.single_apply]
  constructor <;> intro i <;> split <;> omega

theorem confined_lower (hν : IsFreeBoundaryState betaChi ν) (hD : 2 ≤ D) :
    ∃ (D₁ : ℕ) (c : ℝ), 2*D ≤ D₁ ∧ 0 < c ∧ ∀ N : ℕ, 3 ≤ N →
      IsRecord (dyadicLog (boxSum ν)) (5/6) N →
      ∀ᶠ Λ : Finset Site in atTop, ∃ a b : ↥Λ, a.val = -pole D (2^N) ∧ b.val = pole D (2^N) ∧
        ENNReal.ofReal (c * boxDensity ν (2^N)) ≤ ∑' w, confined a b D₁ (2^N) w := by
  obtain ⟨B,hB⟩ := Prediction.shrink hν
  obtain ⟨c,hc,hl⟩ := axial_lower_record hν (6*D)
  refine ⟨B*D,c/2,Nat.mul_le_mul_right D hB.1,half_pos hc,?_⟩
  intro n hn hr
  have hp := pole_box D (2^n)
  have hd : 0 < D := by omega
  have hg := Prediction.inner_lower hν hp.1 hp.2
  have ha := hl n hn hr
  rw [← boxDensity_dyadic,mul_assoc] at ha
  filter_upwards [hB.half hν (by positivity) hp.1 hp.2,
    eventually_ge_atTop ({-pole D (2^n),pole D (2^n)} : Finset Site)] with Λ h hΛ
  let a : ↥Λ := ⟨-pole D (2^n),hΛ (by simp)⟩
  let b : ↥Λ := ⟨pole D (2^n),hΛ (by simp)⟩
  refine ⟨a,b,rfl,rfl,?_⟩
  have he := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (ha.trans hg) zero_le_two)
  rw [div_mul_eq_mul_div]
  simpa only [Prediction.kept,sub_zero,confined,mul_assoc] using he.trans (h a b rfl rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
