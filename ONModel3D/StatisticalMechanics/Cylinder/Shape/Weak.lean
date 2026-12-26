module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Small
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Orientation
import Mathlib.Tactic

/-! Removing the field with the weaker, scale-dependent control of both radial errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

theorem SmallEndpoint.limit {t : ℕ+ → ℝ} (h : SmallEndpoint N β ρ m r t)
    (hρ : 0 < ρ) (hm : 0 < m) (ht : Tendsto t widths (𝓝[>] 0)) :
    Tendsto (fun L => logAt N L β ρ m r (t L) - Real.log (Z N L β r) -
      Real.log (Phi N (signal L ρ r (t L)))) widths (𝓝 0) := by
  have hu := (h.1.max h.2).const_mul (ρ * r / m^2)
  rw [max_self, mul_zero] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ hu)
  filter_upwards [ht.eventually self_mem_nhdsWithin] with L hp
  have ht₀ : 0 ≤ t L := le_of_lt hp
  have hl := width_pos L
  rw [sub_zero, Real.norm_eq_abs, ← mul_max_of_nonneg _ _ (mul_nonneg hl.le ht₀)]
  let x := radialError (Periodic.law N L β (r * L.val)) m
  let y := errorAt N L β ρ m r (t L)
  have h₀ : x ≤ max x y * L.val / L.val := by rw [mul_div_cancel_right₀ _ hl.ne']; exact le_max_left _ _
  have h₁ : y ≤ max x y * L.val / L.val := by rw [mul_div_cancel_right₀ _ hl.ne']; exact le_max_right _ _
  refine (orientation_le hρ hm ht₀ h₀ h₁).trans_eq ?_
  change ρ * r * (max x y * L.val) / m^2 * t L = ρ * r / m^2 * ((L.val:ℝ) * t L * max x y)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
