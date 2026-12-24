module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Slow
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The mean free distance is at most linear in the length, uniformly in all Gibbs
states. In every translation-invariant Gibbs state at an ordered temperature it
grows slower than the length, since the state is a mixture of homogeneous
phases, continuity/stem.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The mean free distance is at most linear in the length. -/
theorem exists_mileage_le (hN : 2 ≤ N.val) (hβ : 0 < β) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ (k : Fin 3) (n : ℕ), mileage β ν p k n ≤ M * (n + 1) := by
  obtain ⟨D, hD, h⟩ := exists_distance_sq (N := N) hN hβ
  refine ⟨(1 + D) / 2, by positivity, fun ν hν p hp k n => ?_⟩
  obtain ⟨-, h1⟩ := h ν hν p hp 0 k n
  simp only [zero_add] at h1
  have hL := memLp_axis hN hβ hν hp k n
  have hn : (0:ℝ) < n + 1 := by positivity
  have h2 : mileage β ν p k n ≤ ∫ σ, ((n + 1 : ℝ) / 2 +
      distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ^ 2 / (2 * (n + 1))) ∂ν.toMeasure := by
    refine integral_mono (hL.integrable one_le_two)
      ((integrable_const _).add (hL.integrable_sq.div_const _)) fun σ => ?_
    set d := distance β (amplitude p σ) 0 (Pi.single k (n : ℤ))
    have h3 : (n + 1 : ℝ) / 2 + d ^ 2 / (2 * (n + 1)) - d = (d - (n + 1)) ^ 2 / (2 * (n + 1)) := by
      field_simp
      ring
    have h4 : 0 ≤ (d - (n + 1 : ℝ)) ^ 2 / (2 * (n + 1)) := by positivity
    simp only
    linarith only [h3, h4]
  rw [integral_add (integrable_const _) (hL.integrable_sq.div_const _), integral_const,
    probReal_univ, one_smul, integral_div] at h2
  have h5 : (∫ σ, distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ^ 2 ∂ν.toMeasure) /
      (2 * (n + 1)) ≤ D / 2 * (n + 1) := by
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans_eq ?_
    ring
  linarith only [h2, h5]

/-- In every translation-invariant Gibbs state the mean free distance grows
slower than the length. -/
theorem tendsto_mileage (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hp : ‖p‖ = 1) (k : Fin 3) :
    Tendsto (fun n : ℕ => mileage β ν p k n / n) atTop (𝓝 0) := by
  have hc := classifies_of_two_le hN hβ
  obtain ⟨P, hP, -⟩ := (hc.decomposition ν).mp ⟨ht, hg⟩
  have hν := (phaseMixture_iff_eq hc.measurable).mp hP
  have hphase (v : MagnetizationSphere N β) : IsPhase β (maximalPhase hβ v) := by
    have he := (hc.ergodic _).mpr ⟨v, rfl⟩
    exact ⟨he.2.1, he.1, ergodic_length_of_two_le hN hβ he⟩
  let κ : Kernel (MagnetizationSphere N β) (SpinConfiguration N) :=
    ⟨fun v => (maximalPhase hβ v).toMeasure, Measure.measurable_of_measurable_coe _ hc.measurable⟩
  have h1 (n : ℕ) : mileage β ν p k n = ∫ v, mileage β (maximalPhase hβ v) p k n ∂P.toMeasure := by
    have hi := (memLp_axis hN hβ hg hp k n).integrable one_le_two
    rw [mileage]
    rw [hν] at hi ⊢
    exact Kernel.integral_comp (a := ()) (κ := Kernel.const Unit P.toMeasure) (η := κ) hi
  obtain ⟨M, hM, hb⟩ := exists_mileage_le (N := N) hN hβ
  simp only [h1, ← integral_div]
  rw [← integral_zero (MagnetizationSphere N β) ℝ (μ := P.toMeasure)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => tendsto_mileage_phase hN hβ (hphase v) hm hp k)
  · have h2 : StronglyMeasurable fun v => ∫ σ, distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ∂κ v :=
      StronglyMeasurable.integral_kernel (measurable_distance β p 0 _).stronglyMeasurable
    exact (h2.measurable.div_const (n:ℝ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (div_nonneg (mileage_nonneg hβ.le _ p k n) (Nat.cast_nonneg n))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, div_zero]
      positivity
    · have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
      rw [div_le_iff₀ (by linarith only [hn1])]
      refine (hb _ (hphase v).gibbs p hp k n).trans ?_
      nlinarith only [hM, hn1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
