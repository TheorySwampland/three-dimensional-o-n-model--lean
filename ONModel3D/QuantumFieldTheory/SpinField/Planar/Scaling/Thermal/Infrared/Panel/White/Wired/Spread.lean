module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Double
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare the two diagonal labels with any aligned pair in the inner
box without changing the temperature or the threshold volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Thermal.Length.Arrival (four)

theorem uniform (ht : Current.BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ (β : Length.Band) (d : ℕ), 1 ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
      ∀ s : ℕ, 1 ≤ s → 100*s ≤ d → ∀ x y : ↥(box N), x.val ∈ box s → y.val ∈ box s →
        four (graph β d N) none none (some x) (some y) 1 ≤
          A * axial (XY.freeState β) s * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s) := by
  obtain ⟨K,hK,hg⟩ := Double.uniform ht
  obtain ⟨T,hT,hp⟩ := point ht
  refine ⟨2*T*K,by positivity,fun β d hd hm => ?_⟩
  filter_upwards [hg β d hd hm, hp β d hm] with N hN hM
  intro s hs hsd x y hx hy
  have hi := Critical.Cut.box_subset (by omega : s ≤ d/8)
  have hr := add_le_add (hN x (hi hx)) (hN y (hi hy))
  have hf := Length.Return.Active.band β
  have hu := (hM s hs hsd x y hx hy).trans
    (mul_le_mul_of_nonneg_left hr (mul_pos hT (hf.axial_pos _)).le)
  rw [← mul_div_assoc, le_div_iff₀ (hf.amplitude_pos _), mul_comm]
  exact hu.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
end
