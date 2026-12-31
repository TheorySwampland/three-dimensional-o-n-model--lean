module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The secant at the selected inner radius has a fourth-power wall
price. The displacement factor in the forward difference estimate
cancels the inverse step length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open scoped Topology

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Observable}

theorem fourth (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (h : PowerPrice u N X 3) :
    ∃ m : ℕ → ℕ, (∀ i, 0 < m i) ∧ Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 0) ∧
      ∀ k : Fin 3, PowerPrice u N (secant N m X k) 4 := by
  obtain ⟨C,hC,m,hm,hl,hw⟩ := length ht hn h
  obtain ⟨G,hG,c,_,hp⟩ := step_bound ht 3 hC
  refine ⟨m,hm,hl,fun k => ⟨G*2^4,by positivity,?_⟩⟩
  intro d hd
  filter_upwards [hw d hd,ratio_room hn hd,
    multiple_order hn hl c hd (by simpa using hd),multiple_order hn hl 2 hd (by simpa using hd),
    ((Gap.fraction_grows tendsto_id hd).comp hn).eventually hp] with i hi hr hc he hu
  have hv := hu hi.1 hi.2.1 (hm i) hc.le hi.2.2 _ (Gap.Tower.Secant.step_box k (m i))
  refine ⟨((hi.1.translate _).sub hi.1).smul _,
    dependsOn_box_mono (by omega : m i + m i ≤ ⌊d*N i⌋₊) (secant_support hi.2.1 k),?_⟩
  have h₁ : 0 < (m i:ℝ) := Nat.cast_pos.mpr (hm i)
  have h₂ : 0 < (⌊d*N i⌋₊:ℝ) := Nat.cast_pos.mpr hr.2.1
  simp only [Function.comp_apply,id_eq] at hv
  rw [secant,prediction_smul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  refine le_trans (b := G * ((N i:ℝ)/⌊d*N i⌋₊)^4) (le_of_eq ?_) ?_
  · field_simp
  rw [mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.2.2 4) hG.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
