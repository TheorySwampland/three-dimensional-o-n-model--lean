module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Splitting the excess above dimension three between summability and a uniform power gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open Finset

def decay (b : ℝ) (z : Site) : ℝ := (1 + ‖z‖)^(-((b+3)/2))

theorem decay_nonneg (b : ℝ) (z : Site) : 0 ≤ decay b z := Real.rpow_nonneg (by positivity) _

theorem decay_sum {b : ℝ} (hb : 3 < b) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ I : Finset Site, ∑ z ∈ I, decay b z ≤ Z := by
  have h : Summable (decay b) :=
    Carrier.Contact.summable_power (r := (b+3)/2) (by linarith only [hb])
  exact ⟨max 1 (∑' z, decay b z),le_max_left _ _,fun I =>
    (h.sum_le_tsum I fun z _ => decay_nonneg _ z).trans (le_max_right _ _)⟩

/-- The same estimate applies on both sides of the cutoff for the
projection. It only needs a lower bound on the available distance
and a second bound relative to the distance from the origin. -/
theorem decay_factor {b g d u : ℝ} (hb : 3 < b) (hb' : b ≤ 4)
    (hg : 0 < g) (hg' : 500000*g ≤ b-3) (hd : 0 < d) (hd' : d ≤ 1)
    (z : Site) (hu : 0 ≤ u) (h₁ : u ≤ d^(1/5000-g))
    (h₂ : u * (1 + ‖z‖) ≤ d^(-(2*g))) :
    u^b ≤ d^(40*g) * decay b z := by
  let p := (b-3)/2
  let q := (b+3)/2
  have hp : 0 ≤ p := by unfold p; linarith only [hb]
  have hq : 0 ≤ q := by unfold q; linarith only [hb]
  have he : 40*g ≤ (1/5000-g)*p + (-(2*g))*q := by
    unfold p q
    linarith only [hg',hg,mul_le_mul_of_nonneg_right hb' hg.le]
  have hz : 0 < 1 + ‖z‖ := by positivity
  have h₂' := (le_div_iff₀ hz).mpr h₂
  calc
    _ = u^p * u^q := by
      rw [← Real.rpow_add_of_nonneg hu hp hq,show p+q=b by unfold p q; ring]
    _ ≤ (d^(1/5000-g))^p * (d^(-(2*g))/(1+‖z‖))^q :=
      mul_le_mul (Real.rpow_le_rpow hu h₁ hp) (Real.rpow_le_rpow hu h₂' hq)
        (Real.rpow_nonneg hu _) (by positivity)
    _ = d^((1/5000-g)*p + (-(2*g))*q) * decay b z := by
      rw [Real.div_rpow (by positivity) hz.le,← Real.rpow_mul hd.le,← Real.rpow_mul hd.le,
        Real.rpow_add hd]
      change _ = _ * (1 + ‖z‖)^(-q)
      rw [Real.rpow_neg hz.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd' he)
      (decay_nonneg _ _)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
