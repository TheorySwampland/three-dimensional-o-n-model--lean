module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Row

/-!
# A fixed positive physical width before the mesh limit

The same constant bounds all observation radii. The width may be
chosen after the radius and before the mesh tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

variable {a : ℕ → Spacing}

theorem fixed_moving (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ j in atTop, ∀ p : ℕ, ρ / 2 ≤ (a j).val * p → (a j).val * p ≤ ρ + 1 →
        ∀ A, UnitTest A → prediction (physical Δ B z (a j) (width δ (a j)) A) p ≤
          C * ρ ^ (-(3 : ℝ)) := by
  obtain ⟨D, hD, hr⟩ := rows hν hS h ht B ha
  refine ⟨8 * D, by positivity, fun ρ hρ => ?_⟩
  have hs := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 16
  rw [mul_zero] at hs
  obtain ⟨n, hn, hn'⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ρ).and
    (hs.eventually_le_const (half_pos hρ))).exists
  filter_upwards [hr n] with δ hδ
  filter_upwards [hδ] with j hj p hp hq A hA
  have hle : 16 * (width δ (a j)).val ≤ p := by
    have h' : (16 : ℝ) * (width δ (a j)).val ≤ p := by
      apply le_of_mul_le_mul_left _ (a j).property
      rw [mul_left_comm]
      exact ((mul_le_mul_of_nonneg_left hj.small (by norm_num : (0:ℝ) ≤ 16)).trans hn').trans hp
    exact_mod_cast h'
  have he := hj.estimate p hle (hq.trans (add_le_add_left hn 1)) A hA
  have hb := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hρ).le hp 3)
    (prediction_nonneg _ _)).trans he
  rw [Real.rpow_neg hρ.le, Real.rpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ 3)]
  linarith only [hb]

theorem fixed_radius (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (ha : Vanishing a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ j in atTop, ∀ A, UnitTest A →
        prediction (physical Δ B z (a j) (width δ (a j)) A) ⌊ρ / (a j).val⌋₊ ≤
          C * ρ ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := fixed_moving hν hS h ht B ha
  refine ⟨C, hC, fun ρ hρ => ?_⟩
  have hp := (floor_radius ha hρ).2
  filter_upwards [hc ρ hρ] with δ hδ
  filter_upwards [hδ, hp.eventually_const_le (half_lt_self hρ),
    hp.eventually_le_const (lt_add_one ρ)] with j hj hl hu
  simp only [div_eq_mul_inv ρ]
  exact hj _ hl hu


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
