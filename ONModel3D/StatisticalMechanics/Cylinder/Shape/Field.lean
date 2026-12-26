module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Match
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Result
import Mathlib.Tactic

/-! Cancellation of the common scaled field and passage to the physical trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem Pressure.of_field (hρ : 0 < ρ)
    (h : ∀ r : ℕ, 0 < r → ∃ t z y, Matching N β ρ p r t z y) : Pressure N β ρ p cStar := by
  intro r hr
  obtain ⟨t,z,y,he⟩ := h r hr
  have h₀ := he.reduce.add (((F_limit hr).comp he.small).const_mul (d N))
  rw [mul_zero, add_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [he.small.eventually self_mem_nhdsWithin] with L hL
  simp only [Function.comp_apply, log_signal L hρ hr (show 0 < t L from hL)]
  ring

theorem field_result (hβ : 0 < β) (hρ : 0 < ρ)
    (h : ∀ r : ℕ, 0 < r → ∃ t z y, Matching N β ρ p r t z y) (ho : Ordered N β) :
    Tendsto (fun L => C N L β p) widths (𝓝 (d N * cStar)) ∧ Asymptotic N β ρ :=
  result hβ hρ (Pressure.of_field hρ h) ho

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
