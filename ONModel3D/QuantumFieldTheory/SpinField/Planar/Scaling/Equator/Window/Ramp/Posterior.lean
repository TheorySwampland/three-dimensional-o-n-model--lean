module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.Ring

/-! A terminal wall needs no uniform estimate beyond the white
channel law at a single site. The posterior is the Gaussian posterior
of the actual infinite-volume measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open scoped InnerProductSpace

open Filter

variable {ν : State} {r : ℕ} {C : ℝ}

def deviation (ν : State) (r : ℕ) (s : ℝ) : ℝ := Real.sqrt (susceptibility ν r) / s

/-- The information of the Gaussian reading against the exact
neighbour vector is the mean logarithm of its likelihood ratio.
The posterior mixture uses the two scalar readings at the same site. -/
def Calibrated (T : Table ν) (r : ℕ) : Prop :=
  ∀ (i : Site) (s : ℝ), 1 ≤ s →
    observedInfo T i s = ∫ p,
      blend ν i (deviation ν r s) (data i (deviation ν r s) p) ∂joint ν

theorem Calibrated.pointBound {T : Table ν} (h : Calibrated T r)
    (hν : IsFreeBoundaryState betaChi ν) (hc : 72 * |betaChi| ≤ C) : PointBound T r C := by
  intro i s hs
  have hx : 0 < susceptibility ν r := NonGaussian.Threshold.boxSum_pos hν r
  have ht : 0 < deviation ν r s :=
    div_pos (Real.sqrt_pos.mpr hx) (zero_lt_one.trans_le hs)
  rw [decomposition i T hν, h i s hs]
  apply (loss ν i ht).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hc ht.le

/-- An empty bottom table and boundedly many exact rectangular records. -/
theorem ramp_of_channels (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ m : ℕ, ∃ d : Rate, 72 * |betaChi| ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ K : Finset (Site × Site), K.card ≤ m →
        ∃ T : Table ν, Calibrated T r ∧ Step d T c r (K.biUnion Layer.rect)) :
    Layer.Ramp ν := by
  apply ramp hν
  intro m
  obtain ⟨d, hc, hd⟩ := h m
  refine ⟨d, ?_⟩
  filter_upwards [hd] with r hr
  intro c K hk
  obtain ⟨T, ht, hs⟩ := hr c K hk
  exact ⟨T, ht.pointBound hν hc, hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Channel
end
