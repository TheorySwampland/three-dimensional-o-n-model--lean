module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
import Mathlib.Tactic.Ring

/-! At the first radius the tower sum is the reading of the spatial average
multiplied by the number of possible centers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget.Trial.Spatial (average)

variable {A : Cost} {r n R q : ℕ} {b : Length.Band} {s : ℕ → ℝ} {K : ℝ}

theorem initial (hn : n ≤ R)
    (h : (∫ σ, (average (view A r R) n 0 σ)^q ∂(Spatial.reference b n 0).toMeasure) ≤
      (K * s n / s r)^q) :
    (∫ σ, (total A r n n σ)^q ∂(Spatial.reference b n 0).toMeasure) ≤
      K^q * (((box n).card:ℝ) * (s n/s r))^q := by
  have hp : 0 < ((box n).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,Critical.mem_box_norm.mpr (by simp)⟩)
  have he (σ) : (total A r n n σ)^q =
      ((box n).card:ℝ)^q * (average (view A r R) n 0 σ)^q := by
    rw [← mul_pow,Equator.Window.Ramp.Budget.Trial.Spatial.average,centered,
      ← mul_div_assoc,mul_comm ((box n).card:ℝ),mul_div_cancel_right₀ _ hp.ne']
    change (∑ i : ↥(box n), A (box (2*n)) (move i.val (box r)) σ)^q = _
    simp only [view,ite_eq_left hn,centered]
    rw [Finset.univ_eq_attach,Finset.sum_attach (box n)
      (fun x => A (box (2*n)) (move x (box r)) σ)]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le _)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

theorem first (h : First b A s K r R) (hl : 2*r ≤ n) (hn : n ≤ R) (i : ↥(box n)) :
    (∫ σ, row A r n n i σ ∂(Spatial.reference b n 0).toMeasure) ≤ K*(s n/s r) := by
  have hi : i.val ∈ move 0 (box n) := by
    rw [centered]
    exact i.property
  have he := h hl hn hi
  rw [centered,mul_div_assoc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
