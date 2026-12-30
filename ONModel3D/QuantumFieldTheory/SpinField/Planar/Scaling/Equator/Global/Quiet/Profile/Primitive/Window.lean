module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Ward
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A primitive in the units of a different wall. Its price loses only
the small amplitude exponent. Replacing the physical tensor by the one
at the wall itself costs one mesh comparison in the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Filter NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter
open Selection.Observation.Estimate
open Discrete (Raw vector vector_sub bounded_vector)
open Selection.Speed (spacing)

def Control.allowance (g : Control) (K : ℝ) := g.cost*K + (g.cost+1)

variable {ν : Grid.Law} {A : Observable} {x t M H d a K : ℝ} {g : Control}

theorem Control.allowance_pos (g : Control) (hK : 0 ≤ K) : 0 < g.allowance K :=
  add_pos_of_nonneg_of_pos (mul_nonneg g.cost_pos.le hK) (add_pos g.cost_pos one_pos)

private theorem vector_move (U : Raw) (x t : ℝ) :
    vector (spacing x) U = exp (4*(x-t)) • vector (spacing t) U := by
  funext i
  simp only [Pi.smul_apply,vector,spacing,exp_neg,inv_inv,smul_smul]
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add]
  push_cast
  rw [show 4*(x-t)+4*t = 4*x by ring]

theorem defect_move (U : Raw) (A : Observable) (x t : ℝ) :
    defect (exp x) (vector (spacing x) U) (inUnit x t A) =
      exp (4*(x-t)) • defect (exp t) (vector (spacing t) U) A := by
  rw [defect,defect,vector_move U x t,inUnit,grad_smul,grad_rescale (exp x) _ (exp_pos t),
    smul_add,smul_smul (exp _) (exp x / exp t),← exp_sub,← exp_add,
    show 3*(x-t)+(x-t) = 4*(x-t) by ring,smul_comm (1/3:ℝ)]

private theorem changed {U W : Raw} (hU : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hW : ∀ i j, IsBoundedObservable (fun σ => W σ i j))
    (hν : IsFreeBoundaryState betaChi ν) (hA : Reading ν (exp x/2) A) :
    m (exp x) (defect (exp x) (vector (spacing x) W) A) ≤
      m (exp x) (defect (exp x) (vector (spacing x) U) A) + Discrete.price (U-W) x := by
  have h₁ (i : Fin 3) : IsBoundedObservable (defect (exp x) (vector (spacing x) U) A i) :=
    (bounded_vector hU (spacing x) i).add
      ((hA.grad hν (half_pos (exp_pos _)).le (exp x) i).bounded.smul (1/3:ℝ))
  have h₂ := bounded_vector (U := U-W) (fun i j => (hU i j).sub (hW i j)) (spacing x)
  have h₃ := m_sub_le h₁ h₂ (exp x)
  have he : defect (exp x) (vector (spacing x) U) A - vector (spacing x) (U-W) =
      defect (exp x) (vector (spacing x) W) A := by
    funext i
    simp only [defect,Pi.sub_apply,Pi.add_apply,vector_sub]
    abel
  rw [he] at h₃
  exact h₃

private theorem unit_price (hK : 0 ≤ K) (ha : a ≤ K)
    (hd : 0 ≤ d) (hx : |x-t| ≤ 2*d)
    (hp : prediction A ⌊exp x⌋₊ ≤ budget 3 (x-t) g.c (g.cost*a)) :
    prediction (inUnit x t A) ⌊exp x⌋₊ ≤ g.allowance K * exp d := by
  have h₁ : g.c*|x-t| ≤ d := by
    linarith only [mul_le_mul_of_nonneg_right g.small (abs_nonneg (x-t)),hx,hd]
  rw [inUnit_price]
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_
  rw [budget,mul_left_comm,← exp_add]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (g.allowance_pos hK).le)
  · exact (mul_le_mul_of_nonneg_left ha g.cost_pos.le).trans
      (le_add_of_nonneg_right (add_pos g.cost_pos one_pos).le)
  linarith only [h₁]

theorem on_wall {U W : Raw} (hν : IsFreeBoundaryState betaChi ν)
    (hU : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hW : ∀ i j, IsBoundedObservable (fun σ => W σ i j))
    (h : Primitive ν (vector (spacing t) U) (exp t) M g.c g.cost g.c a A)
    (hK : 0 ≤ K) (ha : a ≤ K) (hd : 0 ≤ d) (hM : 12*d ≤ g.c*M)
    (hx : |x-t| ≤ 2*d) (hc : Discrete.price (U-W) x ≤ exp (-4*d)) :
    Common ν (vector (spacing x) W) x (g.allowance K) d (inUnit x t A) := by
  have hu : exp (x-t) ∈ Icc (exp (-(g.c*M))) (exp (g.c*M)) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hx.trans (show 2*d ≤ g.c*M by linarith only [hd,hM]))
    exact ⟨exp_le_exp.mpr h₁,exp_le_exp.mpr h₂⟩
  have he : exp (x-t)*exp t = exp x := by rw [← exp_add,sub_add_cancel]
  have hr := h.reading _ hu
  have hp := h.price _ hu
  have hs := h.residual _ hu
  rw [he] at hr hp hs
  rw [← budget_eq 3 _ _ g.rate.le] at hp
  have hr' : Reading ν (exp x/2) (inUnit x t A) := hr.smul _
  refine ⟨hr',unit_price hK ha hd hx hp,fun i => (bounded_vector hW (spacing x) i).add
    ((hr'.grad hν (half_pos (exp_pos _)).le (exp x) i).bounded.smul (1/3:ℝ)),?_⟩
  have h₁ := changed (U := U) (W := W) hU hW hν hr'
  rw [defect_move U A x t,m_smul,abs_of_pos (exp_pos _)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hs (exp_pos (4*(x-t))).le
  rw [mul_left_comm (exp _) g.cost,← exp_add] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show 4*(x-t) + -(g.c*M) ≤ -4*d by linarith only [hM,(abs_le.mp hx).2])) g.cost_pos.le)
  refine (h₁.trans (add_le_add h₃ hc)).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg g.cost_pos.le hK))
    (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
