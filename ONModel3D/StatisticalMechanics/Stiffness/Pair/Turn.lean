module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Follow
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Swirl
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Wave
import Mathlib.Tactic.Linarith

/-! The total energy along a macroscopic wave of angles has uniformly bounded
variations and exponential moments, and the wave with the weight of this energy
leaves a phase invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Cut (natScale)
open Joint (angle bondWeight slope bondSum)
open Orbit
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

theorem turn_ext {Ω : Type*} [TopologicalSpace Ω] {T T' : Turn Ω}
    (h : ∀ t σ, T.move t σ = T'.move t σ) : T = T' := by
  cases T
  cases T'
  congr
  funext t σ
  exact h t σ

theorem regular_mono {Ω : Type*} [TopologicalSpace Ω] {T : Turn Ω} {E X Y W : Ω → ℝ} {C C' : ℝ}
    (h : IsRegular T E X Y W C) (hC : C ≤ C') : IsRegular T E X Y W C' :=
  ⟨h.first, h.second, h.third, fun σ => (h.bound_second σ).trans hC,
    fun σ => (h.bound_third σ).trans hC⟩

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The total energy along a wave, at all large scales. -/
theorem exists_total (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (b : RealTest)
    (hb : HasCompactSupport (⇑b)) : ∃ (C : ℝ) (M : ℝ → ℝ), ∀ᶠ R : ℕ in atTop,
      ∃ U J J₂ J₃ : SpinConfiguration N → ℝ,
        IsRegular (rotation (Ward.generator T hT) (waveAngle b hb R)) U J J₂ J₃ C ∧
        IsSteady ν.toMeasure (rotation (Ward.generator T hT) (waveAngle b hb R)) U ∧
        ∀ s, 0 ≤ s → ∫ σ, Real.exp (s * |J σ|) ∂ν.toMeasure ≤ M s := by
  obtain ⟨K, hK, hK'⟩ := eventually_tame b
  obtain ⟨M, hM⟩ := exists_exp_moment hβ hν hT hK
  let B := Ward.generator T hT
  refine ⟨bondBound B * (β * K), M, ?_⟩
  filter_upwards [Compact.tendsto_natScale.eventually (hK' K le_rfl), eventually_ge_atTop 1] with R hr hR
  rw [waveAngle_eq hb hR]
  set r := natScale R
  let I := incidentBonds (angle r b hb).support
  have h1 : fullEnergy N β (angle r b hb) = bondTotal B 0 I fun _ => β := by
    funext σ
    rw [fullEnergy_apply B, Finset.mul_sum]
    rfl
  refine ⟨fullEnergy N β (angle r b hb), _, _, _, h1 ▸ hr.regular hb hβ B (c := fun _ => β)
    (fun _ => (abs_of_pos hβ).le) I, fun t F hF _ => integral_rotation hν.gibbs B _ t hF, fun s hs => ?_⟩
  have h3 (σ : SpinConfiguration N) : bondTotal B 1 I (next 0 (angle r b hb) fun _ => β) σ =
      -bondSum β T I (bondWeight r (slope r b)) σ := by
    rw [← bondTotal_one hT]
    refine bondTotal_congr (fun e _ => ?_) 1 σ
    rw [next, difference_angle, slopeSign]
    norm_num
  simp only [h3, abs_neg]
  exact hM (tick r) I _ (tick_pos r) hr.single (hr.square I) (hr.total I) s hs

/-- The fourth moment from an exponential moment. -/
theorem integral_fourth_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Continuous X) {c : ℝ}
    (h : ∫ σ, Real.exp (1 * |X σ|) ∂μ ≤ c) : ∫ σ, X σ ^ 4 ∂μ ≤ 24 * c := by
  refine (integral_mono (Turn.integrable_continuous (hX.pow 4)) (Turn.integrable_continuous
    (by fun_prop : Continuous fun σ => 24 * Real.exp (1 * |X σ|))) fun σ => ?_).trans ?_
  · have h1 := Real.pow_div_factorial_le_exp |X σ| (abs_nonneg _) 4
    have h2 : |X σ| ^ 4 = X σ ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h2, div_le_iff₀ (by positivity)] at h1
    simp only [one_mul]
    refine h1.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
    ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
