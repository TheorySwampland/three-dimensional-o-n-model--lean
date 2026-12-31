module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet.Channel
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Product
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The same one-leg gain holds in every Gibbs moment, with no
dependence on the exponent of the moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Synchronous (Reading)
open Direction (Law Signed moment)
open Determinant (predict)
open scoped ENNReal

variable {β : ℝ} {ν : Law} {D A : Finset Site}
  {X : Reading} {b : Bool} {d : Fin 3} {p : ℝ≥0∞}

theorem moment_le (hβ : 0 ≤ β) (hν : IsGibbsState β ν) (h : A ⊆ D)
    (hs : Signed b d X) (hx : DependsOn X (A : Set Site)) (hp : 1 ≤ p) :
    moment ν p (predict β D X) ≤ 8 * harmonic β ν D A 1 * moment ν p X := by
  let K := 8 * harmonic β ν D A 1
  let Y := predict β D |X|
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (Angle.harmonic_nonneg hβ ν h 1)
  have hy : MemLp (K • (Y : SpinConfiguration 2 → ℝ)) p ν.toMeasure :=
    (K • Y).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he : moment ν p |X| = moment ν p X :=
    lpNorm_abs (μ := ν.toMeasure) X.continuous.aestronglyMeasurable p
  calc
    _ ≤ lpNorm (K • (Y : SpinConfiguration 2 → ℝ)) p ν.toMeasure := by
      apply lpNorm_mono_real hy
      intro σ
      rw [Real.norm_eq_abs]
      exact pointwise hβ (resamplesWindow_of_gibbs hν _) h hs hx σ
    _ = K * moment ν p Y := by
      rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg hk]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Transfer.moment_predict hν D |X| hp).trans_eq he) hk

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet
