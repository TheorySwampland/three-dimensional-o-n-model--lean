module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Physical

/-! In a strictly positive field every integer charge occurs with
positive weight. One current with no internal edges suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open FixedCenter.Large.Plane (charge)
open XY.Current

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

theorem unnormalized_coefficient (A : V → ℤ) (q : V → ℝ) :
    unnormalized R A q = XY.coefficient (charge R.u R.v) (R.weaken q).rate (mark A) := by
  rw [unnormalized_eq,Rotor.Z,R.vacuum_relative,Rotor.read,XY.fourier]
  exact mul_div_cancel₀ _ (XY.partition_pos _ _ _).ne'

theorem read_neg (A : V → ℤ) : R.read (mark (-A)) = R.read (mark A) := by
  rw [mark_neg,Rotor.read,XY.Current.fourier_inv]
  rfl

theorem read_zero : R.read (mark 0) = 1 := by
  simp [mark,integerCharge,Rotor.read,XY.fourier_one]

theorem read_pos (hf : ∀ x, 0 < R.f x) (A : V → ℤ) :
    0 < R.read (mark A) := by
  classical
  let m : Arrow (E ⊕ V) → ℕ := fun d =>
    Sum.elim (fun _ => 0) (fun x => if d.2 then (-A x).toNat else (A x).toNat) d.1
  have he : mark A * monomial (direction (charge R.u R.v)) m = 1 := by
    rw [monomial,Fintype.prod_prod_type,Fintype.prod_sum_type]
    have hz : (∏ e : E, ∏ b, direction (charge R.u R.v) (Sum.inl e,b) ^ m (Sum.inl e,b)) = 1 := by
      simp [m]
    rw [hz,one_mul,mark,integerCharge,← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [Fintype.prod_bool]
    change XY.evaluation x ^ A x * (XY.evaluation x ^ (-A x).toNat *
      (XY.evaluation x)⁻¹ ^ (A x).toNat) = 1
    rw [inv_pow,← zpow_natCast,← zpow_natCast,← zpow_neg,← zpow_add,← zpow_add,
      show A x + ((↑(-A x).toNat : ℤ) + -(↑(A x).toNat : ℤ)) = 0 by omega,zpow_zero]
  have hw : 0 < XY.Current.weight (rate R.rate) m := by
    refine Finset.prod_pos fun d _ => div_pos ?_ (by positivity)
    rcases d with ⟨e|x,b⟩
    · simp [m]
    · exact pow_pos (div_pos (hf x) zero_lt_two) _
  have hs := hasSum_coefficient (charge R.u R.v) R.rate (mark A)
  rw [Rotor.read,XY.fourier]
  refine div_pos (lt_of_lt_of_le ?_ ((hs.summable.le_tsum m
    (fun m _ => sector_nonneg _ (rate_nonneg R.rate_nonneg) _ m)).trans_eq hs.tsum_eq))
      (XY.partition_pos _ _ _)
  rw [XY.Current.sector,ite_eq_left he]
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
