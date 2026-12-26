module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Test.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Test.Error
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-! Folded positivity for every real signed stack. Each of the sixteen
actual assignments has four magnetic units and the same vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open NonGaussian Replica
open Free (Dose Legs)
open Probe (assign)
open Terminal (sum_assign_nil sum_assign_cons)
open Collision.Ring (Stack spinUnit spinUnit_pos)

variable {ν : State} {X V Y : Dose}

private theorem two_legs (v y : Site) (F : Legs → ℝ) :
    (∑ τ, F (assign [v,y] τ)) = ∑ c : Bool, ∑ d : Bool, F [(c,v),(d,y)] := by
  have he (c : Bool) :
      (∑ τ, F ((c,v) :: assign [y] τ)) = ∑ d : Bool, F [(c,v),(d,y)] := by
    rw [sum_assign_cons y [] (fun N => F ((c,v)::N)),
      sum_assign_nil (fun N => F ((c,v)::(false,y)::N)),
      sum_assign_nil (fun N => F ((c,v)::(true,y)::N)), Fintype.sum_bool, add_comm]
  rw [sum_assign_cons v [y] F, Fintype.sum_bool, he, he, add_comm]

theorem terms_physical (ν : State) (w : Dose) (p q v y : Site) :
    terms (Free.physical ν w) p q v y =
      Free.observed ν w [(false,p),(false,q)] [(true,v),(true,y)] := by
  refine Eq.trans ?_ (Free.observed_false_pair ν w [] [v,y] p q).symm
  unfold terms
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sum_assign_nil (fun P => ∑ τ, (if a = b then (-1:ℝ) else 1) *
    Free.physical ν w ((a,p)::(b,q)::P) (assign [v,y] τ))]
  exact (two_legs v y (fun N => sign a b * Free.physical ν w [(a,p),(b,q)] N)).symm

theorem terms_nonneg (S : Stack) (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (n : ℕ) (p q v y : Site) : 0 ≤ terms (S.read ν z n) p q v y := by
  let w := Layer.total (S.field z n) Finset.univ
  have hh : 0 ≤ terms (Free.physical ν w) p q v y := by
    rw [terms_physical]
    exact Free.observed_nonneg hν w _ _
  have hc := div_nonneg (pow_nonneg (spinUnit_pos z n).le 4)
    (Layer.vacuum_pos ν (S.field z n) Finset.univ).le
  refine (mul_nonneg hc hh).trans_eq ?_
  simp only [terms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  change _ = sign a b * (spinUnit z n ^ 4 *
    (Free.physical ν w [(a,p),(b,q)] [(c,v),(d,y)] / Layer.vacuum ν (S.field z n) Finset.univ))
  ring

theorem test_nonneg (S : Stack) (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) : 0 ≤ test X V Y (S.read ν z n) :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hx p)
    (Finset.sum_nonneg fun q _ => mul_nonneg (hx q)
      (Finset.sum_nonneg fun v _ => mul_nonneg (hv v)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hy y) (terms_nonneg S hν z n p q v y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
