module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.RMS
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Polynomial

/-! Triangle inequality for the mixed conditional tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory ProbabilityTheory Table.Moment

variable {Ω I J K : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {μ : Measure Ω} {κ : Kernel Ω Ω} {U : I → Ω → ℝ} {G : K → J → Ω → ℝ}

theorem energyNorm_eq (μ : Measure Ω) (κ : Kernel Ω Ω) (U : I → Ω → ℝ) (F : J → Ω → ℝ)
    (a : ℕ) :
    energyNorm μ κ U F a = rms μ (fun σ => Real.sqrt (energy κ U F a σ)) := by
  simp only [energyNorm, rms, Real.sq_sqrt (energy_nonneg _ _ _ _ _)]

theorem energy_triangle [IsMarkovKernel κ] (hU : ∀ i, Bounded (U i))
    (hG : ∀ k j, Bounded (G k j)) (s : Finset K) (a : ℕ) (σ : Ω) :
    Real.sqrt (energy κ U (fun j ω => ∑ k ∈ s, G k j ω) a σ) ≤
      ∑ k ∈ s, Real.sqrt (energy κ U (G k) a σ) := by
  let C (v : Fin a → I) (τ : Ω) := ∏ x, (U (v x) τ - ∫ ω, U (v x) ω ∂κ σ)
  have hv (v) : Bounded (C v) := Bounded.prod _ fun x => (hU _).sub (.const _)
  have he (v j) : (∫ τ, C v τ * (∑ k ∈ s, G k j τ) ∂κ σ) =
      ∑ k ∈ s, ∫ τ, C v τ * G k j τ ∂κ σ := by
    simp_rw [mul_sum]
    exact integral_finsetSum _ fun k _ => ((hv v).mul (hG k j)).integrable _
  have h := sqrt_sum_sq_le s (fun k (z : (Fin a → I) × J) =>
    ∫ τ, C z.1 τ * G k z.2 τ ∂κ σ)
  simp only [Fintype.sum_prod_type, ← he] at h
  exact h

theorem energyNorm_sum [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hU : ∀ i, Bounded (U i)) (hG : ∀ k j, Bounded (G k j)) (s : Finset K) (a : ℕ) :
    energyNorm μ κ U (fun j ω => ∑ k ∈ s, G k j ω) a ≤ ∑ k ∈ s, energyNorm μ κ U (G k) a := by
  simp_rw [energyNorm_eq]
  have hb (k) := bounded_root (energy_bounded κ hU (hG k) a)
  refine le_trans ?_ (rms_sum s hb)
  refine rms_mono (bounded_root (energy_bounded κ hU (fun j => Bounded.sum s
    (fun k => hG k j)) a)) (Bounded.sum _ hb) fun σ => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact energy_triangle hU hG s a σ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
