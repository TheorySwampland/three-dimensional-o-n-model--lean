module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single reverse comparison transfers the entire family of conditional errors to any sufficiently large reference cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ}
    {A : Type} [Fintype A] (Z : A → Observable)

open Real

private theorem threshold {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℕ, ∀ᶠ J : ℝ in atTop, 0 ≤ J ∧ 2 * (C * exp (-(c * (J^K)^γ))) ≤ exp (-J) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/γ)
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2/c),
    eventually_ge_atTop (log (2*C))] with J hJ h₁ h₂
  have hj := zero_le_one.trans hJ
  have hh : J^2 ≤ (J^K)^γ := by
    rw [← rpow_natCast_mul hj,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hJ ((div_lt_iff₀ hγ).mp hK).le
  have h₃ : 2*J ≤ c * (J^K)^γ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hc.le)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp h₁) hj
  refine ⟨hj,?_⟩
  rw [← mul_assoc,← exp_log (show 0 < 2*C by positivity),← exp_add,exp_le_exp]
  linarith only [h₂,h₃]

theorem reverse (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K n₀ : ℕ, ∀ᶠ J : ℝ in atTop, ∀ {r n : ℕ}, n₀ ≤ n → 0 < r → r ≤ n →
      ∀ {A : Type} [Fintype A] (Z : A → Observable), (∀ i, Measurable (Z i)) →
      (∀ i, DependsOn (Z i) (box r : Set Site)) → (∀ σ, ∑ i, |Z i σ| ≤ 2) →
      ∑ i, wallReading ν (Z i) r ≤ exp (-(J^K)) →
      ∑ i, wallReading (freeCube n) (Z i) r ≤ exp (-J) := by
  obtain ⟨γ,c,C,hγ,_,hc,hC,h⟩ := reverseMoment_of_twist hν Current.bounded_twist
  obtain ⟨K,hK⟩ := threshold hγ hc hC
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp h
  refine ⟨K,n₀,?_⟩
  filter_upwards [hK] with J hJ r n hn hr hrn A _ Z hm hs hb hp
  rw [← score_integral Z hm hb] at hp ⊢
  have hg (σ) : score Z r σ / 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (score_bound Z hm hb r σ).1 zero_le_two,
      (div_le_one zero_lt_two).mpr (score_bound Z hm hb r σ).2⟩
  have ht : (∫ σ, score Z r σ / 2 ∂ν.toMeasure) ≤ exp (-(J^K)) := by
    rw [integral_div]
    linarith only [hp,exp_pos (-(J^K))]
  have he := h₀ n hn _ ((score_measurable Z hm hb r).div_const 2)
    (fun _ _ e => congrArg (· / (2:ℝ)) (score_local Z hr hrn hm hs e)) hg _
      (pow_nonneg hJ.1 K) ht
  rw [integral_div,div_le_iff₀' zero_lt_two] at he
  exact he.trans hJ.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
