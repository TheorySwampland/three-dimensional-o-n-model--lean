module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Equation

/-! At a mark split 1 - 2 q sin² into the time already used
and the second harmonic on the remaining circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation

open Sector StatisticalMechanics.PhaseDiagram.XY.Current

variable {I E : Type} [DecidableEq I] {T : Table I} {q : I → ℝ}

def Radial (q : I → ℝ) (T : Table I) : Prop :=
  ∀ (x : I) (p n : I → ℕ), T (p + unit x) (n + unit x) q = q x * T p n q

theorem Radial.diff (h : Radial q T) (x : I) : Radial q (Occupation.diff x T) := by
  intro y p n
  simp only [Occupation.diff,ContinuousMap.sub_apply]
  rw [add_right_comm p (unit y),add_right_comm n (unit y),h,h,mul_sub]

theorem Radial.mark (h : Radial q T) (x : I) : Radial q (Occupation.mark x T) := by
  intro y p n
  simp only [Occupation.mark,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,h y p n,((h.diff x).diff x) y p n]
  ring

def double (x : I) : I → ℕ := unit x + unit x

theorem Radial.expand (h : Radial q T) (x : I) (p n : I → ℕ) :
    Occupation.mark x T p n q = (1-q x) * T p n q +
      (T (p + double x) n q + T p (n + double x) q) / 2 := by
  simp only [Occupation.mark,Occupation.diff,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,h x p n,double,← add_assoc]
  ring

variable [Fintype I] [Fintype E] (g : Graph I E)

theorem base_radial (hq : 0 ≤ q) : Radial q (base g) := by
  intro x p n
  change tagged g q (p + unit x) (n + unit x) = q x * tagged g q p n
  rw [tagged,tagged,ratePower_add,ratePower_add,monomial_mul,monomial_mul,
    mul_div_mul_right_eq_div]
  simp only [unit,ratePower_single,Function.comp_apply]
  linear_combination
    (ratePower (Real.sqrt ∘ q) p * ratePower (Real.sqrt ∘ q) n *
      StatisticalMechanics.PhaseDiagram.XY.coefficient g.charge (g.weaken q)
        (monomial StatisticalMechanics.PhaseDiagram.XY.evaluation p /
          monomial StatisticalMechanics.PhaseDiagram.XY.evaluation n)) *
    Real.sq_sqrt (show 0 ≤ q x from hq x)

def marked : List I → Table I
  | [] => base g
  | x :: w => mark x (marked w)

theorem marked_equation (w : List I) : Equation g (marked g w) := by
  induction w with
  | nil => exact base_equation g
  | cons x _ ih => exact ih.mark x

theorem marked_radial (hq : 0 ≤ q) (w : List I) : Radial q (marked g w) := by
  induction w with
  | nil => exact base_radial g hq
  | cons x _ ih => exact ih.mark x

theorem marked_cons (hq : 0 ≤ q) (x : I) (w : List I) (p n : I → ℕ) :
    marked g (x :: w) p n q = (1-q x) * marked g w p n q +
      (marked g w (p + double x) n q + marked g w p (n + double x) q) / 2 :=
  (marked_radial g hq w).expand x p n

theorem marked_nonneg (hq : 0 ≤ q) (hu : q ≤ 1) (w : List I) (p n : I → ℕ) :
    0 ≤ marked g w p n q := by
  induction w generalizing p n with
  | nil => exact tagged_nonneg g q p n
  | cons x w ih =>
    rw [marked_cons g hq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hu x)) (ih p n))
      (div_nonneg (add_nonneg (ih _ _) (ih _ _)) zero_le_two)

theorem marked_lower (hq : 0 ≤ q) (hu : q ≤ 1) (w : List I) :
    (w.map (fun x => 1-q x)).prod * vacuum g q ≤ marked g w 0 0 q := by
  induction w with
  | nil =>
    change (1:ℝ) * vacuum g q ≤ tagged g q 0 0
    rw [one_mul,tagged_zero]
  | cons x w ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,marked_cons g hq]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hu x))).trans
      (le_add_of_nonneg_right (div_nonneg (add_nonneg (marked_nonneg g hq hu _ _ _)
        (marked_nonneg g hq hu _ _ _)) zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation
end
