module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Joint
import Mathlib.Tactic.Linarith

/-! The nonnegative auxiliary windows pay exactly twice their
one-color second moment in the absolute dot-product bound.
The bound is invariant under translations and color changes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory StatisticalMechanics Critical
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Mesh (input_of_free)
open Stress.Fixed.Construction.Signal (variance variance_eq_spinForm field_eq_weightedSpin)
open NonGaussian (betaChi)

variable {ν : State} {S : Finset Site} {w : Site → ℝ} {l : ℕ}

theorem component (h : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x)
    (S : Finset Site) (o : Site) (j : Fin 2) :
    (∫ σ, magnetic S w j (shift o σ) ^ 2 ∂ν.toMeasure) = variance ν S w / 2 := by
  have ha := input_of_free h
  simp_rw [magnetic_shift,field_eq_weightedSpin]
  erw [ha.symmetric.integral_weightedSpin_sq ha.reflected.stationary]
  rw [← variance_shift ν S w o,variance_eq_spinForm]
  norm_num [abs_of_nonneg (hw _)]

theorem fixed (h : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x)
    (S : Finset Site) (o o' : Site) (j j' : Fin 2) :
    (∫ σ, magnetic S w j (shift o σ) ^ 2 ∂ν.toMeasure) =
      ∫ σ, magnetic S w j' (shift o' σ) ^ 2 ∂ν.toMeasure := by
  rw [component h hw,component h hw]

theorem small (h : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x)
    {o : Site} {ε : ℝ} (he : ε ≤ 1)
    (hm : ((∫ σ, Energy.reading o l w 0 σ ^ 2 ∂ν.toMeasure)-1)^2 ≤ ε) :
    variance ν (box l) w ≤ 4 := by
  simp only [Energy.reading,component h hw] at hm
  nlinarith only [he,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
