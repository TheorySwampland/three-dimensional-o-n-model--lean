module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Array

/-! The erased line with one mark, written with the same endpoint
and block conventions as the receiving copy of the exchange. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open StatisticalMechanics.Susceptibility.Average Trail
open Component (between)
open NonGaussian.Relative.Weak (State)
open Twist.Row.Label.Moment (total total_zero total_succ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (R : Rotor V E) (P : Site → V) {D : Finset Site} {M C u : ℝ}

theorem one_eq (D : Finset Site) (x y : V) :
    (∑ a : Fin 1 → ↥D,
      between (erase R) x (List.ofFn fun i => P (a i)) y
        (partition (erase R)) full / (erase R).Z 1) =
      ∑ z : ↥D, between (erase R) x [P z] y
        (partition (erase R)) full / (erase R).Z 1 := by
  let F := fun L => between (erase R) x L y (partition (erase R)) full / (erase R).Z 1
  change total D P (0+1) F = ∑ z : ↥D, F [P z]
  rw [total_succ,← Finset.sum_coe_sort D]
  simp only [total_zero]

theorem one_le (hd : D.Nonempty) (hM : 0 ≤ C * M) (x y : ↥D)
    (hu : (∑ z : ↥D, (State.ofGraph R.base 1 P).pair x z) ≤ C * D.card * u)
    (ht : (∑ a : Fin 1 → ↥D, between (erase R) (P x) (List.ofFn fun i => P (a i)) (P y)
      (partition (erase R)) full / (erase R).Z 1) ≤ C * M *
        ((State.ofGraph R.base 1 P).pair x y + (D.card:ℝ)⁻¹ *
          ∑ z ∈ D, (State.ofGraph R.base 1 P).pair x z)) :
    (∑ z : ↥D, between (erase R) (P x) [P z] (P y)
      (partition (erase R)) full / (erase R).Z 1) ≤ C * M *
        ((State.ofGraph R.base 1 P).pair x y + C * u) := by
  rw [one_eq,← Finset.sum_coe_sort D] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hM)
  rw [inv_mul_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hd : 0 < (D.card:ℝ)),
    ← mul_assoc,mul_comm (D.card:ℝ)]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
