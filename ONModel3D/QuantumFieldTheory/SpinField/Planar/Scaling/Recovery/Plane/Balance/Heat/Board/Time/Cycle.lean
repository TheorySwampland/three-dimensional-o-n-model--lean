module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word
import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ring

/-! Eliminate the virtual indices around a periodic time word.
Each pair of consecutive physical rows receives one vertical bond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix Finset
open StatisticalMechanics.Cylinder

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {m : ℕ} [NeZero m]

theorem trace_gram (A : Fin m → Matrix J J ℝ) (c : Fin m → X → ℝ) (v : X → J → ℝ)
    (h : ∀ t j k, A t j k = ∑ x, c t x * v x j * v x k) :
    (List.ofFn A).prod.trace = ∑ x : Fin m → X,
      (∏ t, c t (x t)) * ∏ t, (∑ j, v (x t) j * v (x (t+1)) j) := by
  rw [Diagonal.trace_word]
  simp only [h,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e := Equiv.arrowCongr (Equiv.addRight (1 : Fin m)).symm (Equiv.refl J)
  rw [← e.sum_comp (fun z =>
    (∏ t, c t (x t)) * ∏ t, v (x t) (z t) * v (x (t+1)) (z t))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : (∏ t, v (x (t+1)) (z (t+1))) = ∏ t, v (x t) (z t) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun t => v (x t) (z t))
  have hz (t : Fin m) : e z t = z (t+1) := rfl
  simp only [hz,Finset.prod_mul_distrib,he,mul_assoc,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
