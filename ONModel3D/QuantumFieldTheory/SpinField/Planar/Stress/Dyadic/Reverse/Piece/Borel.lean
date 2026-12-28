module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Extend the one-piece inequality to every bounded Borel test without
changing the observation set or the comparison constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {k r : ℕ}

theorem promote (hF : Test r F)
    (h : ∀ G : Observable, Continuous G → (∀ σ, 0 ≤ G σ) → DependsOn G (box r : Set Site) →
      |cut ν (D ∪ K) G - cut ν D G| ≤ M * average k G) :
    |cut ν (D ∪ K) F - cut ν D F| ≤ M * average k F := by
  obtain ⟨R, G, hc, hs, hb, hν, hk⟩ := approx ν (freeCube k) hF.bounded hF.support
  let g := fun n σ => |G n σ|
  have hl (μ : Measure (SpinConfiguration 2))
      (he : ∀ᵐ σ ∂μ, Tendsto (fun n => G n σ) atTop (𝓝 (F σ))) :
      ∀ᵐ σ ∂μ, Tendsto (fun n => g n σ) atTop (𝓝 (F σ)) := by
    filter_upwards [he] with σ hσ
    simpa only [abs_of_nonneg (hF.range σ).1] using hσ.abs
  have hd (E : Finset LatticeBond) :
      Tendsto (fun n => cut ν E (g n)) atTop (𝓝 (cut ν E F)) := by
    unfold cut
    refine tendsto_integral_of_dominated_convergence (fun σ => R * factor ν E σ)
      (fun n => ((hc n).abs.fun_mul (continuous_factor _ _)).aestronglyMeasurable)
      ((continuous_factor ν E).integrable_of_hasCompactSupport (.of_compactSpace _)
        |>.const_mul R) ?_ ?_
    · intro n
      filter_upwards with σ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (factor_pos _ _ _)]
      exact mul_le_mul_of_nonneg_right (by simpa [g] using hb n σ) (factor_pos _ _ _).le
    · filter_upwards [hl _ hν] with σ hσ
      exact hσ.mul_const _
  have ha : Tendsto (fun n => average k (g n)) atTop (𝓝 (average k F)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => (hc n).abs.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun σ => by simpa [g] using hb n σ) (hl _ hk)
  exact le_of_tendsto_of_tendsto ((hd _).sub (hd _)).abs (ha.const_mul M)
    (Eventually.of_forall fun n => h (g n) (hc n).abs (fun _ => abs_nonneg _)
      (fun _ _ he => congrArg (fun t : ℝ => |t|) (hs n he)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
