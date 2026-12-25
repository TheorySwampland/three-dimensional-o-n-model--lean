module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Differentiate the folded insertion in one pair of Cartesian coordinates.
A derivative in the first coordinate cannot remove a sine probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} [DecidableEq I]
  {α β : ℝ → ℝ} {v w : ℝ} (a : I)

private theorem coord_deriv (x : I → ℝ) (i : I) (hd : HasDerivAt α v 0) :
    HasDerivAt (fun t : ℝ => (x + α t • (Pi.single a 1 : I → ℝ)) i)
      (v * (Pi.single a 1 : I → ℝ) i) 0 :=
  (hd.mul_const ((Pi.single a 1 : I → ℝ) i)).const_add (x i)

private theorem pair_deriv (x : I → ℝ) (i j : I) (h : α 0 = 0) (hd : HasDerivAt α v 0) :
    HasDerivAt (fun t : ℝ => (x + α t • (Pi.single a 1 : I → ℝ)) i * (x + α t • (Pi.single a 1 : I → ℝ)) j)
      (v * pair a x i j) 0 := by
  refine ((coord_deriv a x i hd).mul (coord_deriv a x j hd)).congr_deriv ?_
  simp only [h,zero_smul,add_zero,pair]
  ring

omit [DecidableEq I] in
private theorem word_cons (x : I → ℝ) (i : I) (l : List I) :
    word x (i::l) = x i * word x l := rfl

private theorem word_deriv (x : I → ℝ) (l : List I) (h : α 0 = 0) (hd : HasDerivAt α v 0) :
    HasDerivAt (fun t : ℝ => word (x + α t • (Pi.single a 1 : I → ℝ)) l)
      (v * (l.count a : ℝ) * word x (l.erase a)) 0 := by
  induction l with
  | nil => simp [word,hasDerivAt_const]
  | cons i l ih =>
    refine ((coord_deriv a x i hd).mul ih).congr_deriv ?_
    simp only [h,zero_smul,add_zero,List.count_cons]
    by_cases hi : i = a
    · subst i
      simp only [Pi.single_eq_same,beq_self_eq_true,↓reduceIte,List.erase_cons_head,
        Nat.cast_add,Nat.cast_one]
      by_cases hm : a ∈ l
      · have he : word x l = x a * word x (l.erase a) :=
          ((List.perm_cons_erase hm).map x).prod_eq
        rw [he]
        ring
      rw [List.count_eq_zero_of_not_mem hm]
      push_cast
      ring
    · have hne : ¬ (i == a) = true := by simpa using hi
      rw [Pi.single_eq_of_ne hi,ite_eq_right hne,List.erase_cons_tail hne,word_cons]
      push_cast
      ring

variable [Fintype E] (g : Graph I E)

private theorem energy_deriv (u : I → Circle) (x y : I → ℝ)
    (h : α 0 = 0) (k : β 0 = 0) (hd : HasDerivAt α v 0) (hk : HasDerivAt β w 0) :
    HasDerivAt (fun t : ℝ => energy g u (x + α t • (Pi.single a 1 : I → ℝ))
        (y + β t • (Pi.single a 1 : I → ℝ))) (v * drift g a u x + w * drift g a u y) 0 := by
  unfold energy drift
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun e _ => ?_
  have hx := pair_deriv a x (g.left e) (g.right e) h hd
  have hy := pair_deriv a y (g.left e) (g.right e) k hk
  exact ((hx.add hy).const_mul _).congr_deriv (by ring)

variable [Fintype I]

private theorem signal_deriv (u : I → Circle) (y : I → ℝ)
    (k : β 0 = 0) (hk : HasDerivAt β w 0) :
    HasDerivAt (fun t : ℝ => signal u (y + β t • (Pi.single a 1 : I → ℝ))) (w • ds a u y) 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  simp only [signal,Pi.smul_apply,smul_eq_mul,ds,mul_assoc (2 * re (u i / u j))]
  exact ((pair_deriv a y i j k hk).const_mul (2 * re (u i / u j))).congr_deriv (by ring)

private theorem cost_deriv (c : ℝ) (P : Pay I) (u : I → Circle) (x y : I → ℝ)
    (h : α 0 = 0) (k : β 0 = 0) (hd : HasDerivAt α v 0) (hk : HasDerivAt β w 0) :
    HasDerivAt (fun t : ℝ => cost g c P u (x + α t • (Pi.single a 1 : I → ℝ))
        (y + β t • (Pi.single a 1 : I → ℝ)))
      (w * P (ds a u y) * Real.exp (energy g u x y) +
        cost g c P u x y * (v * drift g a u x + w * drift g a u y)) 0 := by
  have hp := P.hasFDerivAt.comp_hasDerivAt 0 (signal_deriv a u y k hk)
  have hi := (energy_deriv a g u x y h k hd hk).exp
  refine ((hp.const_add c).mul hi).congr_deriv ?_
  simp only [Function.comp_apply,h,k,zero_smul,add_zero,cost,map_smul,smul_eq_mul]
  ring

theorem insert_deriv (c : ℝ) (P : Pay I) (p : XY.Charge I) (l : List I)
    (u : I → Circle) (x y : I → ℝ) (α β : ℝ → ℝ) (v w : ℝ)
    (h : α 0 = 0) (k : β 0 = 0) (hd : HasDerivAt α v 0) (hk : HasDerivAt β w 0) :
    HasDerivAt (fun t : ℝ => insert g c P p l u (x + α t • (Pi.single a 1 : I → ℝ))
        (y + β t • (Pi.single a 1 : I → ℝ)))
      (v * dx g c P p l a u x y + w * dy g c P p l a u x y) 0 := by
  have hw := (word_deriv a x l h hd).const_mul (re (p u))
  refine (hw.mul (cost_deriv a g c P u x y h k hd hk)).congr_deriv ?_
  simp only [h,k,zero_smul,add_zero,dx,dy,insert]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step
end
