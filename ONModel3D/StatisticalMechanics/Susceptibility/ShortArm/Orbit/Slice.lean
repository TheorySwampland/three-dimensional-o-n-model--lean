module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Integral
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Put
import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! It suffices to compare the two symmetrized densities for each fixed
exterior pattern after resampling the cube. The multiplicative factor
outside the cube can vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open MeasureTheory FixedCenter.Large
open ShortArm.Flag (Bond)
open LeeYang (prior)
open Cut (cube)
open Resample (put integral_put continuous_put)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ} {c : ℝ}

def sweep (a : Fin N) (U : Finset Site) (D : Finset Bond) (F : Pattern N Λ → ℝ)
    (σ : Pattern N Λ) := avg fun ε => F (Sign.flip a (turn U D ε) σ)

theorem continuous_sweep (a : Fin N) (U : Finset Site) (D : Finset Bond)
    {F : Pattern N Λ → ℝ} (hF : Continuous F) : Continuous (sweep a U D F) :=
  continuous_avg (f := fun σ ε => F (Sign.flip a (turn U D ε) σ))
    fun _ => hF.comp (Sign.continuous_flip _)

private theorem integrable_slice (hi : cube z r ⊆ Λ) {F : Pattern N Λ → ℝ}
    (hF : Continuous F) :
    Integrable (fun σ => ∫ τ, F (put hi σ τ) ∂prior ↥(box r) N) (prior ↥Λ N) := by
  apply Sign.integrable_of_continuous
  have ht := continuous_parametric_integral_of_continuous (μ := prior ↥(box r) N)
    (f := fun σ τ => F (put hi σ τ)) (hF.comp (continuous_put hi)) isCompact_univ
  simpa only [Measure.restrict_univ] using ht

theorem compare (a : Fin N) (hi : cube z r ⊆ Λ) (D : Finset Bond)
    {F G : Pattern N Λ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hs : ∀ σ, (∫ τ, sweep a (cube z r) D F (put hi σ τ) ∂prior ↥(box r) N) ≤
      c * ∫ τ, sweep a (cube z r) D G (put hi σ τ) ∂prior ↥(box r) N) :
    (∫ σ, F σ ∂prior ↥Λ N) ≤ c * ∫ σ, G σ ∂prior ↥Λ N := by
  have hf := continuous_sweep a (cube z r) D hF
  have hg := continuous_sweep a (cube z r) D hG
  have eq {W : Pattern N Λ → ℝ} (hw : Continuous W) :
      (∫ σ, W σ ∂prior ↥Λ N) =
        ∫ σ, ∫ τ, sweep a (cube z r) D W (put hi σ τ) ∂prior ↥(box r) N ∂prior ↥Λ N :=
    (integral_avg a (cube z r) D hw).symm.trans
      (integral_put hi (continuous_sweep a (cube z r) D hw))
  rw [eq hF,eq hG,← integral_const_mul]
  exact integral_mono (integrable_slice hi hf) ((integrable_slice hi hg).const_mul c) hs

theorem scaled {F H : Pattern N Λ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hH : Continuous H)
    (hc : LeeYang.mean H F ≤ c) :
    (∫ τ, b * (F τ * Real.exp (H τ)) ∂prior ↥Λ N) ≤
      c * ∫ τ, b * Real.exp (H τ) ∂prior ↥Λ N := by
  rw [integral_const_mul,integral_const_mul,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (LeeYang.partition_pos hH)).mp hc) hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
end
