module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a favorable translated location to the requested center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram

variable {b : Length.Band} {A : Cost} {r R p : ℕ}

theorem Local.recenter (h : Local b A) (o : Site) (r R p : ℕ) :
    (∫ σ, (A (StatisticalMechanics.move o (box R)) (StatisticalMechanics.move o (box r)) σ)^p
      ∂(XY.freeState b).toMeasure) =
      ∫ σ, (A (box R) (box r) σ)^p ∂(XY.freeState b).toMeasure := by
  simp only [h.translate]
  exact Shift.integral b o (f := fun σ => A (box R) (box r) σ ^ p)
    ((h.continuous _ _).pow _)

theorem Local.elementary (h : Local b A) (hr : r ≤ R) (p : ℕ) :
    (∫ σ, (A (box R) (box r) σ)^p ∂(XY.freeState b).toMeasure) ≤ (2:ℝ)^p := by
  have hi : Integrable (fun σ => (A (box R) (box r) σ)^p) (XY.freeState b).toMeasure :=
    ((h.continuous _ _).pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (integral_mono hi (integrable_const ((2:ℝ)^p)) (fun σ =>
    pow_le_pow_left₀ (h.nonneg _ _ _) (h.upper (Critical.Cut.box_subset hr) σ) p)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])

theorem stabilize {j : ℕ} {q s C V M x : ℝ}
    (hp : 1 ≤ p) (hx : 0 < x) (hx' : x ≤ ((j:ℝ)+1)*q) (hq : q ≤ C*s) :
    M * (V * x^p) ≤ ((max 1 (M*V) * ((j:ℝ)+1) * C) * s)^p := by
  have hm := le_max_left (1:ℝ) (M*V)
  have hM' : M * V ≤ (max 1 (M*V))^p :=
    (le_max_right ..).trans (le_self_pow₀ hm (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hM' (pow_nonneg hx.le _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg_left (hx'.trans
    (mul_le_mul_of_nonneg_left hq (by positivity))) (zero_le_one.trans hm)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
