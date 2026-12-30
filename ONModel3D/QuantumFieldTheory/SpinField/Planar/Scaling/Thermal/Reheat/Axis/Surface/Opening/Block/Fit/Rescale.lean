module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import Mathlib.Tactic.FieldSimp

/-! Changing the susceptibility unit preserves every noisy reading.
The height multiplier is uniform throughout the thermal band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open Critical NonGaussian Equator.Window
open Recovery.Block.Fit (factor factor_pos)
open Recovery.Layer (rescale_fits)
open StatisticalMechanics.PhaseDiagram

variable {ν : Ramp.Channel.State} {a : Spacing} {K r : ℕ} {V A B : Finset Site} {H d β : ℝ}

theorem mass_le (hν : Detect.Row β ν) (hr : 1 ≤ r)
    (ha : Recovery.Layer.radius a ≤ K*r) :
    Recovery.Panel.mass ν a ≤ factor K * boxSum ν r := by
  have hn : 2*(3*(4*Recovery.Layer.radius a)) ≤ 24*((K+1)*r) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hs : r ≤ 24*((K+1)*r) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hh := hν.boxSum_scale hr hs
  refine (hν.boxSum_mono hn).trans ?_
  refine ((div_le_iff₀ (by positivity)).mp hh).trans_eq ?_
  unfold factor
  push_cast
  field_simp

theorem rescale (hν : Detect.Row β ν) (h : Budget ν (boxSum ν r) H d V A B)
    (hr : 1 ≤ r) (ha : Recovery.Layer.radius a ≤ K*r) :
    Budget ν (Recovery.Panel.mass ν a) (H * factor K) d V A B := by
  obtain ⟨Y,hY,hc⟩ := h
  have hp : 0 < Recovery.Panel.mass ν a :=
    zero_lt_one.trans_le (hν.one_le_boxSum _)
  have hq := zero_lt_one.trans_le (hν.one_le_boxSum r)
  refine ⟨_,rescale_fits hY hq hp (mass_le hν hr ha),?_⟩
  unfold Infrared.Panel.Reads
  simp only [Infrared.Panel.rescale_vector hp]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
