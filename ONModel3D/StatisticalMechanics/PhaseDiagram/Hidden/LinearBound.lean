module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AlignedLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme
import Mathlib.Tactic.Linarith

/-! Passing the finite comparison of continuity/state.md, lines 19–23,
through translation averaging. Retention of the two linear bounds is
enough when the auxiliary observable has the same expectation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Amplitude (alignedUpdate)

variable {N : ℕ+} {i j : Fin N} {hij : i ≠ j} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem readings_sum_smul (μ : ProbabilityMeasure (SpinConfiguration N))
    {ι : Type*} (S : Finset ι) (d : ι → ℝ) (F : ι → C(SpinConfiguration N,ℝ)) :
    readings μ (∑ e ∈ S, d e • F e) = ∑ e ∈ S, d e * readings μ (F e) := by
  simp only [readings,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ (fun e _ =>
    ((F e).continuous.const_mul (d e)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_const_mul]

theorem Retains.readings_eq_of_linear_bound (h : Retains hij β μ ν)
    (F G : C(SpinConfiguration N,ℝ)) (K : ℝ) (he : readings μ G = readings ν G)
    (hd : ∀ᶠ D : Finset Site in atTop, |readings μ F - readings (alignedUpdate hij β D μ) F| ≤
      K * (readings (alignedUpdate hij β D μ) G - readings μ G)) :
    readings μ F = readings ν F := by
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) : Integrable F ρ.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (fun σ => K * G σ) ρ.toMeasure :=
    (G.continuous.const_mul K).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, F σ + K * G σ ∂ρ.toMeasure) = readings ρ F + K * readings ρ G := by
    rw [integral_add (hi ρ) (hj ρ),integral_const_mul]
    rfl
  have hs (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, F σ - K * G σ ∂ρ.toMeasure) = readings ρ F - K * readings ρ G := by
    rw [integral_sub (hi ρ) (hj ρ),integral_const_mul]
    rfl
  have hl := h.lower (fun σ => F σ + K * G σ) (F.continuous.add (G.continuous.const_mul K))
    (readings μ F + K * readings μ G) (by
      filter_upwards [hd] with D hD
      rw [ha]
      linarith only [(abs_le.mp hD).2])
  have hu := h.upper (fun σ => F σ - K * G σ) (F.continuous.sub (G.continuous.const_mul K))
    (readings μ F - K * readings μ G) (by
      filter_upwards [hd] with D hD
      rw [hs]
      linarith only [(abs_le.mp hD).1])
  rw [ha,he] at hl
  rw [hs,he,sub_le_sub_iff_right] at hu
  exact le_antisymm (le_of_add_le_add_right hl) hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
