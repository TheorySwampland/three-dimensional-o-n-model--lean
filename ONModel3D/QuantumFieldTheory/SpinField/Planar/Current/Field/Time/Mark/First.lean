module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a positive field, a mark with two field ends can be estimated
by averaging over a single ordinary endpoint. The small magnetization
allows the first-return contribution to be absorbed locally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average Trail
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian
open Relative.Weak (State)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {D : Finset Site} {P : Site → V} {C u f M : ℝ}

theorem pair_eq (P : Site → V) (x y : Site) :
    (State.ofGraph R.base 1 P).pair x y = Bridge.response R.base 1 (P x) (P y) := by
  rw [Bridge.response_one]
  simp only [State.pair,State.ofGraph,map_div,Bridge.Arm.relabel_evaluation,Bridge.Graph.weaken_one]

variable [DecidableEq V]

theorem lower_pair (x y : V) :
    Bridge.response R.base 1 x y ≤ R.read (evaluation x / evaluation y) := by
  have h := Exchange.response_le R.base R.field zero_le_one 1 x y
  rw [show Scaling.Thermal.Length.Source.table (1 : V → ℝ) 1 = 1 by
    funext a; cases a <;> rfl] at h
  rw [← Ghost.ordinary]
  exact h

/-- The field-to-site leg reading still contains the part after the
first arrival at the field. Its excess is at most one product of moments. -/
theorem leg_le (z y : V) :
    R.read (evaluation z ^ 2 / evaluation y) ≤
      2 * fromSite R y (time z) + R.moment y 1 * R.moment z 2 := by
  have h := Exchange.marked_le R.graph zero_le_one le_rfl
    (b := none) zero_lt_one (some y) (some z)
  rw [Bridge.pairResponse_comm,Ghost.leg,point_full,Ghost.field,Ghost.double,
    Pi.one_apply,div_one] at h
  exact h

theorem recover (x y : V) (hx : R.moment x 1 ≤ f) :
    Bridge.response R.base 1 x y * R.moment x 2 ≤
      2 * f * R.read (evaluation x ^ 2 / evaluation y) := by
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_left (lower_pair R x y) (R.read_nonneg _)).trans
    (Ghost.triangle R x y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two) (R.read_nonneg _))

theorem first_site (hC : 0 ≤ C) (hf : 0 ≤ f) (hs : 4*C*f^2 ≤ u)
    (hm : ∀ z : ↥D, R.moment (P z) 1 ≤ f) (z : ↥D)
    (hl : D.card * u ≤ C * ∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y) :
    D.card * u * R.moment (P z) 2 ≤
      8*C*f * ∑ y : ↥D, fromSite R (P y) (time (P z)) := by
  have hn : 0 ≤ R.moment (P z) 2 := R.read_nonneg _
  have h := mul_le_mul_of_nonneg_right hl hn
  rw [mul_assoc C,Finset.sum_mul] at h
  have hb (y : ↥D) : (State.ofGraph R.base 1 P).pair z y * R.moment (P z) 2 ≤
      2 * f * (2 * fromSite R (P y) (time (P z)) + f * R.moment (P z) 2) := by
    rw [pair_eq]
    exact (recover R _ _ (hm z)).trans (mul_le_mul_of_nonneg_left
      ((leg_le R _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm y) hn)))
        (mul_nonneg zero_le_two hf))
  have h' := h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hb y) hC)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at h'
  linarith only [h',mul_le_mul_of_nonneg_right hs
    (mul_nonneg (Nat.cast_nonneg D.card) hn)]

theorem field_first (hC : 0 ≤ C) (hu : 0 < u) (hf : 0 ≤ f) (hs : 4*C*f^2 ≤ u)
    (hd : D.Nonempty) (hm : ∀ z : ↥D, R.moment (P z) 1 ≤ f)
    (hl : ∀ z : ↥D, D.card * u ≤ C * ∑ y : ↥D, (State.ofGraph R.base 1 P).pair z y)
    (ht : ∀ y : ↥D, (∑ z : ↥D, fromSite R (P y) (time (P z))) ≤ f * M) :
    (∑ z : ↥D, expectation R (time (P z))) ≤ 16 * C * (f^2/u) * M := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hd
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    first_site R hC hf hs hm z (hl z)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ht y)
    (mul_nonneg (mul_nonneg (by norm_num) hC) hf))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at h'
  simp only [Trail.first,← Finset.mul_sum]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hu]
  apply le_of_mul_le_mul_left _ hn
  linarith only [h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
