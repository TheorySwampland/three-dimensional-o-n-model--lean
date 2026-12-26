module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Pair

/-! The two color charges are trivial exactly when the sum and the
difference of their directed net flows both carry trivial charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram
open Five.Angular (Flow character tip)
open Arrow (net)

variable {V E : Type}

theorem square_root (x : V → Circle) : ∃ y : V → Circle, y * y = x := by
  refine ⟨fun i => Circle.exp ((x i : ℂ).arg / 2), ?_⟩
  funext i
  rw [Pi.mul_apply, ← Circle.exp_add, add_halves, Circle.exp_arg]

theorem charge_eq_one {p : XY.Charge V} (h : p * p = 1) : p = 1 := by
  ext x : 1
  obtain ⟨y, rfl⟩ := square_root x
  rw [map_mul]
  exact congrArg (fun q : XY.Charge V => q y) h

variable [Fintype E]

def charge (u v : E → V) (m : E → ℤ) : XY.Charge V :=
  ∏ e, (XY.evaluation (u e) / XY.evaluation (v e)) ^ m e

theorem charge_add (u v : E → V) (m n : E → ℤ) :
    charge u v (m+n) = charge u v m * charge u v n := by
  simp only [charge, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem charge_sub (u v : E → V) (m n : E → ℤ) :
    charge u v (m-n) = charge u v m / charge u v n := by
  simp only [charge, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

theorem balance (u v : E → V) (m n : E → ℤ) :
    (charge u v (m+n) = 1 ∧ charge u v (m-n) = 1) ↔
      (charge u v m = 1 ∧ charge u v n = 1) := by
  rw [charge_add, charge_sub, div_eq_one]
  constructor
  · rintro ⟨hm, he⟩
    rw [← he] at hm ⊢
    exact ⟨charge_eq_one hm, charge_eq_one hm⟩
  · rintro ⟨hm, hn⟩
    simp only [hm, hn, one_mul, and_self]

theorem character_net (u v : E → V) (m : Flow E) :
    XY.Current.monomial (character u v) m = charge u v (net m) := by
  rw [XY.Current.monomial, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Fintype.prod_bool, character, tip, Bool.false_eq_true, ↓reduceIte, net,
    zpow_sub, zpow_natCast, div_eq_mul_inv, ← inv_pow]
  simp only [mul_inv_rev, inv_inv]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end
