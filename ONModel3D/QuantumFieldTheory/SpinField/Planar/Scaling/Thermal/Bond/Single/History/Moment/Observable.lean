module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Cost.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Stability

import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.Linarith

/-! Project an arbitrary continuous local observable onto the exterior of a
ball and compare its reflected pairing with that same projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Shell (mirror)
open scoped Topology

variable {ν : State} {m k : ℕ}

def DX (ν : State) (X : Bond.Observable) (t : ℝ) := ‖Single.predicted ν t X‖

theorem DX_sq (ν : State) (X : Bond.Observable) (t : ℝ) :
    DX ν X t ^ 2 = ∫ σ, resample betaChi (ball t) X σ ^ 2 ∂ν.toMeasure := by
  rw [DX,← real_inner_self_eq_norm_sq,Single.predicted,Single.vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk,sq]

theorem square_X (hν : IsFreeBoundaryState betaChi ν) (X : Bond.Observable) (m : ℕ) :
    (∫ σ, resample betaChi (box m) X σ ^ 2 ∂ν.toMeasure) ≤ DX ν X m ^ 2 := by
  let Y : C(SpinConfiguration 2,ℝ) := ⟨_,continuous_resample betaChi (box m) X⟩
  let Z : Bond.Observable := ⟨_,continuous_resample betaChi (ball m) X⟩
  have hb : ball (m:ℝ) ⊆ box m := by
    intro x hx
    simpa only [Nat.ceil_natCast] using (Finset.mem_filter.mp hx).1
  have he : (∫ σ, Z σ * Y σ ∂ν.toMeasure) = ∫ σ, Y σ ^ 2 ∂ν.toMeasure := by
    have hg := (NonGaussian.Threshold.state_of_free hν).gibbs
    have hh := exterior_pair hν (ball m) X Y (fun σ η => wall_fill_of_subset hb X σ η)
    exact hh.symm.trans (Stiffness.Window.integral_mul_resample hg (box m) X)
  have h₁ : Integrable (fun σ => Z σ ^ 2) ν.toMeasure := (Z.continuous.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ : Integrable (fun σ => Y σ ^ 2) ν.toMeasure := (Y.continuous.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₃ : Integrable (fun σ => Z σ * Y σ) ν.toMeasure := (Z.continuous.mul Y.continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h := integral_mono (h₃.const_mul 2) (h₁.add h₂)
    (show (fun σ => 2 * (Z σ * Y σ)) ≤ (fun σ => Z σ ^ 2) + (fun σ => Y σ ^ 2) from
      fun σ => by simpa only [Pi.add_apply,mul_assoc] using two_mul_le_add_sq (Z σ) (Y σ))
  simp only [Pi.add_apply,integral_const_mul,integral_add h₁ h₂,he] at h
  rw [DX_sq]
  change (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ ∫ σ, Z σ ^ 2 ∂ν.toMeasure
  linarith only [h]

theorem mirror_le_DX (hν : IsFreeBoundaryState betaChi ν) (X : Bond.Observable)
    {r : ℕ} (hX : DependsOn X (box r : Set Site)) (hk : r < k) :
    mirror ν X k ≤ DX ν X (k-1:ℕ) := by
  let m := k-1
  have hb : IsBoundedObservable X := .of_continuous X.continuous
  have he : gibbsAverage (box m) X = resample betaChi (box m) X := by
    funext σ
    exact integral_updateLaw betaChi (box m) σ X
  rw [← Shell.mirror_resample hν (show m < k by unfold m; omega) hb
    (dependsOn_box_mono (show r ≤ m by unfold m; omega) hX)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine (mirror_square_le hν (hb.gibbsAverage _) k).trans ?_
  rw [he]
  exact square_X hν X m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
