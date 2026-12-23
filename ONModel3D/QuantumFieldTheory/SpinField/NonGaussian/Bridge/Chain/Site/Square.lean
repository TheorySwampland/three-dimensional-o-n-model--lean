module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Bare

/-! Sum the six orders over both ends of the path. In terms of legs, arms and tails at the site, the centred square is one nonnegative combination for every real centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open scoped ENNReal

namespace Place
variable {P : Type} (A : Place P) (x : A.I) {a ψ : A.I → ℝ}

/-- The centred square on a path from a to a, marked at x and centred at t. -/
theorem second_positive (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (t : ℝ) :
    0 ≤ t^2 * A.legLeg x a a - 4 * t * A.legArm x a ψ a + 2 * A.armArm x ψ a ψ a +
      4 * A.legTail x a ψ ψ a := by
  let g := A.graph
  have hw := walk_nonneg g
  let L (c y e : A.I) := walk g [(x,c),(x,y),(y,e)]
  let S (y c z e : A.I) := walk g [(x,y),(y,c),(x,z),(z,e)]
  let T (c y z e : A.I) := walk g [(x,c),(x,y),(y,z),(z,e)]
  have hJ : 0 ≤ A.legLeg x a a := mul_nonneg (A.double_nonneg x)
    (weigh_nonneg ha fun _ => weigh_nonneg ha fun _ => hw _)
  have hN : 0 ≤ A.legArm x a ψ a := mul_nonneg (A.double_nonneg x)
    (weigh_nonneg ha fun _ => weigh_nonneg hψ fun _ => weigh_nonneg ha fun _ => hw _)
  have hS : 0 ≤ A.armArm x ψ a ψ a := mul_nonneg (A.double_nonneg x) (weigh_nonneg hψ fun _ =>
    weigh_nonneg ha fun _ => weigh_nonneg hψ fun _ => weigh_nonneg ha fun _ => hw _)
  have hT : 0 ≤ A.legTail x a ψ ψ a := mul_nonneg (A.double_nonneg x) (weigh_nonneg ha fun _ =>
    weigh_nonneg hψ fun _ => weigh_nonneg hψ fun _ => weigh_nonneg ha fun _ => hw _)
  rcases le_total t 0 with ht | ht
  · have := mul_nonneg (neg_nonneg.mpr ht) hN
    have := mul_nonneg (sq_nonneg t) hJ
    linarith
  have r₁ (c e : A.I) : walk g (line c [x] e) = walk g [(x,c),(x,e)] :=
    congrArg (nu g) (run_flip g c x _)
  have r₂ (c y e : A.I) : walk g (line c [x,y] e) = L c y e := congrArg (nu g) (run_flip g c x _)
  have r₃ (c y e : A.I) : walk g (line c [y,x] e) = L e y c := by
    refine congrArg (nu g) ((run_perm g (List.reverse_perm [(c,y),(y,x),(x,e)]).symm).trans ?_)
    exact congrArg (act (bare g x e)) (run_mirror g [(x,y),(y,c)])
  have r₄ (c y z e : A.I) : walk g (line c [x,y,z] e) = T c y z e :=
    congrArg (nu g) (run_flip g c x _)
  have r₅ (c y z e : A.I) : walk g (line c [y,x,z] e) = S y c z e := by
    refine congrArg (nu g) ((run_flip g c y _).trans ?_)
    exact (run_perm g (l' := [(y,x),(y,c),(x,z),(z,e)]) (List.Perm.swap ..)).trans (run_flip g y x _)
  have r₆ (c y z e : A.I) : walk g (line c [y,z,x] e) = T e z y c := by
    refine congrArg (nu g) ((run_perm g (List.reverse_perm [(c,y),(y,z),(z,x),(x,e)]).symm).trans ?_)
    exact congrArg (act (bare g x e)) (run_mirror g [(x,z),(z,y),(y,c)])
  have hc (f h : A.I → A.I → ℝ) (hh : ∀ c e, 2*t*f c e ≤ h c e) :
      2*t*weigh a (fun c => weigh a (f c)) ≤ weigh a fun c => weigh a (h c) := by
    rw [← weigh_mul]
    refine weigh_mono ha fun c => ?_
    rw [← weigh_mul]
    exact weigh_mono ha (hh c)
  have h₀ := hc _ _ fun c e => order_bare g hψ x c e ht
  simp only [aroundWalk,r₁,r₂,r₃,r₄,r₅,r₆,weigh_add,weigh_mul] at h₀
  have hN₁ : (weigh a fun c => weigh a fun e => weigh ψ fun y => L c y e) =
      weigh a fun c => weigh ψ fun y => weigh a fun e => L c y e :=
    congrArg (weigh a) (funext fun c => weigh_swap ..)
  have hN₂ : (weigh a fun c => weigh a fun e => weigh ψ fun y => L e y c) =
      weigh a fun c => weigh ψ fun y => weigh a fun e => L c y e := (weigh_swap ..).trans hN₁
  have hT₁ : (weigh a fun c => weigh a fun e => weigh ψ fun y => weigh ψ fun z => T c y z e) =
      weigh a fun c => weigh ψ fun y => weigh ψ fun z => weigh a fun e => T c y z e :=
    congrArg (weigh a) (funext fun c => (weigh_swap ..).trans
      (congrArg (weigh ψ) (funext fun y => weigh_swap ..)))
  have hy (f : A.I → A.I → A.I → A.I → ℝ) :
      (weigh a fun c => weigh a fun e => weigh ψ fun y => weigh ψ fun z => f c e z y) =
        weigh a fun c => weigh a fun e => weigh ψ fun y => weigh ψ fun z => f c e y z :=
    congrArg (weigh a) (funext fun c => congrArg (weigh a) (funext fun e => weigh_swap ..))
  have hT₂ := (hy fun c e y z => T c y z e).trans hT₁
  have hT₃ : (weigh a fun c => weigh a fun e => weigh ψ fun y => weigh ψ fun z => T e y z c) =
      weigh a fun c => weigh ψ fun y => weigh ψ fun z => weigh a fun e => T c y z e :=
    (weigh_swap ..).trans hT₁
  have hT₄ := (hy fun c e y z => T e y z c).trans hT₃
  have hS₁ : (weigh a fun c => weigh a fun e => weigh ψ fun y => weigh ψ fun z => S y c z e) =
      weigh ψ fun y => weigh a fun c => weigh ψ fun z => weigh a fun e => S y c z e := by
    refine Eq.trans ?_ (weigh_swap ..)
    exact congrArg (weigh a) (funext fun c => (weigh_swap ..).trans
      (congrArg (weigh ψ) (funext fun y => weigh_swap ..)))
  have hS₂ := (hy fun c e y z => S y c z e).trans hS₁
  rw [hN₁,hN₂,hT₁,hT₂,hT₃,hT₄,hS₁,hS₂] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ (A.double_nonneg x)
  change 0 ≤ t^2 * (A.double x * _) - 4 * t * (A.double x * _) + 2 * (A.double x * _) +
    4 * (A.double x * _)
  linarith only [h₁]
end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
