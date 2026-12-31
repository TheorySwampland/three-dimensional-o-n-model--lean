module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Wall
public import ONModel3D.StatisticalMechanics.GibbsLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair the lattice difference with any bounded exterior reading using the original Gibbs state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
open Stress.Fixed.Shell (mirror)
open Stress.Fixed.Construction (prediction_le_integral freeCube)
open Stress.Fixed.Construction.Displacement (inBox_bounded)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Classical Topology

open Stress.Fixed.Construction (wallReading)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}

theorem pair_wall (hν : IsFreeBoundaryState betaChi ν) {s : ℕ} {M : ℝ}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (s-1) : Set Site)ᶜ) (hm : ∀ σ, |Y σ| ≤ M) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤ wallReading ν X s * M := by
  have hu := hX.gibbsAverage (box (s-1))
  have he : (∫ σ, gibbsAverage (box (s-1)) X σ * Y σ ∂ν.toMeasure) =
      ∫ σ, X σ * Y σ ∂ν.toMeasure := by
    apply integral_gibbsAverage_mul (free_isGibbs hν) hX hY
    intro σ η
    refine hy fun x hx => ?_
    have hh : x ∉ box (s-1) := hx
    simp only [fillRegion,dite_eq_right hh]
  rw [← he,wallReading,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hu.mul hY).integrable ν).abs ((hu.integrable ν).abs.mul_const _) ?_)
  intro σ
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hm σ) (abs_nonneg _)

theorem jump_exterior (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ ∀ r s R L : ℕ, 1 ≤ r → r+b*s ≤ R →
      2*(K*R) ≤ L → ∀ u ∈ box s, ∀ X Y : Observable, ∀ M : ℝ, Continuous X →
      DependsOn X (box r : Set Site) → (∀ σ, |X σ| ≤ 1) →
      Measurable Y → DependsOn Y (box (L-1) : Set Site)ᶜ → (∀ σ, |Y σ| ≤ M) →
      |∫ σ, jump u b X σ * Y σ ∂ν.toMeasure| ≤ D * ((R:ℝ)/L)^b * M := by
  obtain ⟨K,hK,D,hD,hd⟩ := jump_prediction hν ht b
  obtain ⟨C,hC,hc⟩ := Recovery.Smooth.Exterior.compare hν ht
  refine ⟨K,hK,C*D,mul_pos hC hD,?_⟩
  intro r s R L hr hR hL u hu X Y M hX hx hb hY hy hm
  have hk : R ≤ K*R := Nat.le_mul_of_pos_left _ hK
  have hl : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hJ : IsBoundedObservable (jump u b X) := .of_continuous (continuous_jump hX b u)
  have hj := jump_support (inBox_bounded ν (.of_continuous hX) hx) hν hu b
  have hh := hc L (by omega) _ hJ (hj.enlarge (by omega)).dependsOn
  refine (pair_wall hν hJ ⟨hY,M,hm⟩ hy hm).trans (mul_le_mul_of_nonneg_right (hh.trans ?_)
    ((abs_nonneg _).trans (hm (exterior 0))))
  rw [mul_assoc,div_pow,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (by positivity)).mpr (hd r s R L hr hR hL u hu X hX hx hb)) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
