module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine both ways of paying for a reserved center into a single
nonnegative function. This function is fixed before the ordered list
of marks is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Relative.Weak (State)

variable {V E : Type} [Fintype V] [Fintype E] {R : Rotor V E}
    {D : Finset Site} {P : Site → V} {C u f M : ℝ}

def price (R : Rotor V E) (P : Site → V) (D : Finset Site) (u f : ℝ) (z : V) : ℝ :=
  (sample R D P 1 (evaluation z ^ 2) +
    f / (u * D.card) * sample R D P 2 (evaluation z ^ 2)) / D.card

variable [DecidableEq V]

namespace Row

variable (h : Row R P D C u f M)
include h

theorem size_pos : 0 < (D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h.nonempty

theorem sum_one :
    (∑ z : ↥D, sample R D P 1 (evaluation (P z)^2)) ≤ D.card * (4*f*M) := by
  simp only [sample_one]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun x _ => h.one x)).trans_eq (by simp)

theorem sum_two :
    (∑ z : ↥D, sample R D P 2 (evaluation (P z)^2)) ≤ (D.card:ℝ)^2 * ((4*C^2+6)*u*M) := by
  have hx (x : ↥D) : (∑ y : ↥D, ∑ z : ↥D, R.read
      (evaluation (P z)^2 / (evaluation (P x) * evaluation (P y)))) ≤
      D.card * ((4*C^2+6)*u*M) := by
    refine (Finset.sum_le_sum (fun y _ => h.two x y)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    have hc := h.cost
    have hm := h.price
    linarith only [mul_le_mul_of_nonneg_left (h.upper x) (by positivity : 0 ≤ 2*C*M)]
  simp only [sample_succ,sample_zero,div_div]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _x : ↥D, D.card * ((4*C^2+6)*u*M))
    (Finset.sum_le_sum fun x _ => ?_) ?_
  · rw [Finset.sum_comm]
    exact hx x
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem price_one (z : V) :
    sample R D P 1 (evaluation z ^ 2) ≤ D.card * Mark.price R P D u f z := by
  rw [Mark.price,mul_div_cancel₀ _ h.size_pos.ne']
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg h.field (mul_nonneg h.density.le h.size_pos.le)) (sample_nonneg ..))

theorem price_nonneg : 0 ≤ Mark.price R P D u f := by
  intro z
  exact nonneg_of_mul_nonneg_right ((sample_nonneg ..).trans (h.price_one z)) h.size_pos

theorem price_two (z : V) :
    f * sample R D P 2 (evaluation z ^ 2) ≤
      (C+1)*u*D.card * (D.card * Mark.price R P D u f z) := by
  have hu := h.density
  have hd := h.size_pos
  have hb := le_add_of_nonneg_left (b := sample R D P 1 (evaluation z ^ 2))
    (a := f / (u * D.card) * sample R D P 2 (evaluation z ^ 2)) (sample_nonneg ..)
  refine le_trans (b := u * D.card * (D.card * Mark.price R P D u f z)) ?_ ?_
  · rw [Mark.price,mul_div_cancel₀ _ hd.ne']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    exact le_of_eq (by field_simp)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hu.le (by linarith only [h.cost])) hd.le)
    (mul_nonneg hd.le (h.price_nonneg z))

theorem price_sum :
    (∑ z : ↥D, Mark.price R P D u f (P z)) ≤ (4*C^2+10)*f*M := by
  have hu := h.density
  have hd := h.size_pos
  simp only [Mark.price,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [div_le_iff₀ hd]
  refine (add_le_add h.sum_one (mul_le_mul_of_nonneg_left h.sum_two
    (div_nonneg h.field (by positivity)))).trans_eq ?_
  field_simp
  ring

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
