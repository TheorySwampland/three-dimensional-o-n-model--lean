module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Cap.Definition
import Mathlib.Tactic.Ring

/-! The one-sided cap closes to the doubled angular transfer link. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix NonGaussian
open Light.Slab
open Recovery.Plane.Balance
open Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker

variable {X : Type} [Fintype X] (D : Double X) (n : ℕ)

theorem vertical_apply (u v : D.SpinTable n) :
    vertical D n u v = Kernel.vertical betaChi (Angular.canonical n) u v := by
  rw [vertical, Matrix.mul_apply]
  refine Eq.trans ?_ (Layer.legs_eq n u v)
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem weight_nonneg (u : D.SpinTable n) : 0 ≤ D.weight n u := by
  have h j x : 0 ≤ D.internal n j u x := by
    unfold Double.internal
    split
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun x _ => h 0 x)) (Finset.prod_nonneg fun x _ => h 1 x)

private theorem diagonal_nonneg (u v : D.SpinTable n) : 0 ≤ D.diagonal n (u,v) := by
  unfold Double.diagonal Kernel.half
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem cap_sum (u v : D.SpinTable n) :
    (∑ z, cap D n z u * cap D n z v) =
      (Real.sqrt (D.weight n u) * Real.sqrt (D.weight n v)) *
      (Kernel.vertical (betaChi/2) (Angular.canonical n) (u ∘ D.bind 1) (v ∘ D.bind 1) *
        Kernel.vertical (betaChi/2) (Angular.canonical n) (u ∘ D.bind 0) (v ∘ D.bind 0)) := by
  let A := Real.sqrt (D.weight n u)
  let B := Real.sqrt (D.weight n v)
  let F (z : D.Ports n 1 × D.Ports n 0) :=
    openLegsHalf n (D.bind 1) (D.bind 0) u z * openLegsHalf n (D.bind 1) (D.bind 0) v z
  calc
    _ = ∑ z, (A*B)*F z := by
      exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm A _ B _
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg ((A*B)*·)
      refine Eq.trans ?_ (openLegsHalf_eq n (D.bind 1) (D.bind 0) u v)
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem cap_pair (u v : D.SpinTable n) :
    (∑ z, cap D n z u * cap D n z v) = D.diagonal n (u,v) := by
  have hnonneg : 0 ≤ ∑ z, cap D n z u * cap D n z v := by
    rw [cap_sum]
    unfold Kernel.vertical
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Finset.prod_nonneg ?_) (Finset.prod_nonneg ?_))
    all_goals exact fun _ _ => (Real.exp_pos _).le
  apply (sq_eq_sq₀ hnonneg (diagonal_nonneg D n u v)).mp
  rw [cap_sum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (weight_nonneg D n u),
    Real.sq_sqrt (weight_nonneg D n v), vertical_half_sq, vertical_half_sq]
  refine Eq.trans ?_ (D.weight_eq n u v)
  apply congrArg (D.weight n u * D.weight n v * ·)
  refine (Layer.openLegs_eq n (D.bind 1) (D.bind 0) u v).symm.trans ?_
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem tip_eq : reflected (tip D n) = Layer.link (Layer.legs n) (D.diagonal n) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp only [reflected, Matrix.sum_apply, Matrix.kronecker_apply, tip, Matrix.diagonal_mul, Layer.link,
    Matrix.of_apply]
  calc
    _ = (∑ z, cap D n z u * cap D n z v) * (leg D n u x * leg D n v y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr (by ext; simp) fun z _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [cap_pair]; simp only [leg, Matrix.of_apply, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
