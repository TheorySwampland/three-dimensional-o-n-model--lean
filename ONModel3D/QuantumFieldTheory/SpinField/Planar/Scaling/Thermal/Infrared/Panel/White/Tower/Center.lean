module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Choice
import Mathlib.Tactic.Positivity

/-! Every fixed moment of a centered local prediction is controlled
by its spatial first-moment rate throughout a finite thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Spatial (Scale)

theorem center (ht : Current.BoundedTwist) {K δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ < 3) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : Length.Band} {A : Cost} {s : ℕ → ℝ} {r R : ℕ},
      Scale s δ K → Local b A → 1 ≤ r → r ≤ R → First b A s K r R → ∀ o : Site,
      (∫ σ, (A (move o (box R)) (move o (box r)) σ)^p ∂(XY.freeState b).toMeasure) ≤
        (C*(s R/s r))^p := by
  let j := 2*p-2
  have hj : 2+j = 2*p := by unfold j; omega
  obtain ⟨V,_,h⟩ := raised ht hK hδ hδ' hp hj
  obtain ⟨M,hM,h'⟩ := position ht p hp
  obtain ⟨C,hC,hc⟩ := choice hK hδ j
  have h₀ : 1 ≤ max 1 (M*V) * ((j:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨max 1 (M*V) * ((j:ℝ)+1) * C,one_le_mul_of_one_le_of_one_le h₀ hC,?_⟩
  intro b A s r R hs hl hr hR hf o
  rw [hl.recenter]
  rcases hc s hs r R hr hR with h₁ | ⟨n,hn,hn',he⟩
  · have hu := div_pos (hs.positive R (hr.trans hR)) (hs.positive r hr)
    refine (hl.elementary hR p).trans (pow_le_pow_left₀ zero_le_two ?_ p)
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hC) h₀) hu.le)
  have ht' : n ≤ 256^j*n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨c,h₁,h₂,h₃⟩ := h hs hl hr hn (by omega) hf
  obtain ⟨i,hi⟩ := cheap h₂
  exact (h' hl hr hn ht' hn' i).trans
    ((mul_le_mul_of_nonneg_left (h₃ i) (zero_le_one.trans hM)).trans
      (stabilize hp (h₁ i) hi he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
