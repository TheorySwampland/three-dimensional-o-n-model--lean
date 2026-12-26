module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Thermal
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Relative
import Mathlib.Tactic

/-! Only one relative field estimate at vanishing mass is needed for each fixed pair of aspect ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

theorem SmallEndpoint.expand {t : ℕ+ → ℝ} (h : SmallEndpoint N β ρ m r t)
    (hρ : 0 < ρ) (hm : 0 < m) (ht : Tendsto t widths (𝓝[>] 0))
    (hl : Tendsto (fun L => (L.val : ℝ) * t L) widths atTop) :
    Tendsto (fun L => logAt N L β ρ m r (t L) - Real.log (Z N L β r) -
      signal L ρ r (t L) + main N L ρ r + d N * r * cStar -
      d N * F r (t L)) widths (𝓝 0) := by
  have hr := NeZero.pos r
  have hx := ((h.limit hρ hm ht).add ((log_Phi_limit N).comp (signal_limit hρ hr hl))).sub
    (((F_limit hr).comp ht).const_mul (d N))
  rw [add_zero, mul_zero, sub_zero] at hx
  refine hx.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with L hL
  simp only [Function.comp_apply, log_signal L hρ hr (show 0 < t L from hL), main]
  ring

omit [NeZero r] in
theorem Relative.of_matched (hρ : 0 < ρ) (hm : 0 < m)
    (h : ∀ r : ℕ, ∀ [NeZero r], Matched N β ρ m r) : Relative N β ρ := by
  intro r hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨t,ht,hl,h₁,h₂,hh⟩ := h r
  have hd := (hh.sub (h₁.expand hρ hm ht hl)).add
    ((h₂.expand hρ hm ht hl).const_mul (r:ℝ))
  rw [sub_zero,mul_zero,add_zero] at hd
  refine hd.congr fun L => ?_
  rw [defect, thermal_relative, signal, signal, Nat.cast_one]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
