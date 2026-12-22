module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Identity

/-! Relative transverse marks start at a prescribed remaining radius. They satisfy the original first-step equation even if that radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {Q : I → ℝ}
def tag (Q : I → ℝ) (x : I) (T : Table I) :=
  Q x • T + (1/2:ℝ) • Occupation.diff x (Occupation.diff x T)

def table (g : Graph I E) (Q : I → ℝ) : List I → Table I
  | [] => base g
  | x::l => tag Q x (table g Q l)

theorem equation_tag (h : Equation g T) (Q : I → ℝ) (x : I) : Equation g (tag Q x T) := by
  intro a p n y hy
  let D := Occupation.diff x (Occupation.diff x T)
  have hd : Equation g D := (h.diff x).diff x
  have ha (i : I) : active i (tag Q x T) p n =
      Q x • active i T p n + (1/2:ℝ) • active i D p n := by
    simp only [active,tag,Pi.add_apply,Pi.smul_apply,smul_add,D]
    abel
  have hc : close a (tag Q x T) p n =
      Q x • close a T p n + (1/2:ℝ) • close a D p n := by
    ext q
    simp only [close,tag,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul,D]
    ring
  simp only [ha,hc,ContinuousMap.add_apply,ContinuousMap.smul_apply,map_add,map_smul,
    smul_eq_mul,h a p n y hy,hd a p n y hy,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (g.jump a _) (1/2:ℝ),mul_left_comm (g.jump a _) (Q x),← Finset.mul_sum]
  ring

omit [Fintype I] in
theorem radial_tag (h : Radial q T) (Q : I → ℝ) (x : I) : Radial q (tag Q x T) := by
  intro y p n
  simp only [tag,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,h y p n,((h.diff x).diff x) y p n]
  ring

theorem equation (g : Graph I E) (Q : I → ℝ) (l : List I) : Equation g (table g Q l) := by
  induction l with
  | nil => exact base_equation g
  | cons x _ ih => exact equation_tag ih Q x

theorem radial (g : Graph I E) (Q : I → ℝ) (hq : 0 ≤ q) (l : List I) :
    Radial q (table g Q l) := by
  induction l with
  | nil => exact base_radial g hq
  | cons x _ ih => exact radial_tag ih Q x

theorem table_cons (g : Graph I E) (Q : I → ℝ) (hq : 0 ≤ q) (x : I) (l : List I) (p n : I → ℕ) :
    table g Q (x::l) p n q = (Q x-q x)*table g Q l p n q +
      (table g Q l (p+double x) n q + table g Q l p (n+double x) q)/2 := by
  simp only [table,tag,Occupation.diff,Pi.add_apply,Pi.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    radial g Q hq l x p n,double,← add_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
