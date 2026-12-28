module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The panel recovered from a cover has noise measured in units of the small
cube. Changing to the physical mesh unit preserves its observation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit

open Critical NonGaussian Scaling.Equator.Window
open Threshold (boxSum_scale boxSum_mono boxSum_pos)

variable {ν : Ramp.Channel.State} {a : Spacing} {K r : ℕ} {V A B : Finset Site} {H ε : ℝ}

def factor (K : ℕ) : ℝ := (24 * ((K:ℝ) + 1))^2 * slidingConstant

theorem factor_pos (K : ℕ) : 0 < factor K :=
  mul_pos (by positivity) slidingConstant_pos

theorem mass_le (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (ha : Layer.radius a ≤ K*r) :
    Recovery.Panel.mass ν a ≤ factor K * boxSum ν r := by
  have hn : 2*(3*(4*Layer.radius a)) ≤ 24*((K+1)*r) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hs : r ≤ 24*((K+1)*r) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hh := boxSum_scale hν hr hs
  refine (boxSum_mono hν hn).trans ?_
  refine ((div_le_iff₀ (by positivity)).mp hh).trans_eq ?_
  unfold factor
  push_cast
  field_simp

theorem rescale (hν : IsFreeBoundaryState betaChi ν) (h : Budget ν (boxSum ν r) H ε V A B)
    (hr : 1 ≤ r) (ha : Layer.radius a ≤ K*r) :
    Budget ν (Recovery.Panel.mass ν a) (H * factor K) ε V A B := by
  obtain ⟨Y,hY,hc⟩ := h
  have hp : 0 < Recovery.Panel.mass ν a := boxSum_pos hν _
  refine ⟨_,Layer.rescale_fits hY (boxSum_pos hν r) hp (mass_le hν hr ha),?_⟩
  rwa [Layer.rescale_cost ν hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
