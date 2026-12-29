module

public import UniqueCFT.Entropy.WordTrial
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! The two independent vacuum representations on the completed complex Hilbert tensor product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Product (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Completion (H ⊗[ℂ] H)

def pair (x y : H) : Product H := ↑(x ⊗ₜ[ℂ] y)

theorem inner_pair (x y z w : H) :
    inner ℂ (pair x y) (pair z w) = inner ℂ x z * inner ℂ y w := by
  rw [pair,pair,Completion.inner_coe,TensorProduct.inner_tmul]

theorem norm_pair (x y : H) : ‖pair x y‖ = ‖x‖ * ‖y‖ := by
  rw [pair,Completion.norm_coe,TensorProduct.norm_tmul]

def first (y : H) : H →L[ℂ] Product H :=
  Completion.toComplL.comp ((TensorProduct.mkL ℂ H H).flip y)

def second (x : H) : H →L[ℂ] Product H :=
  Completion.toComplL.comp (TensorProduct.mkL ℂ H H x)

theorem first_apply (x y : H) : first y x = pair x y := rfl

theorem second_apply (x y : H) : second x y = pair x y := rfl

theorem total_pair {P : Product H → Prop} (hc : IsClosed {x | P x})
    (ha : ∀ x y, P x → P y → P (x+y)) (hp : ∀ x y, P (pair x y)) (x : Product H) :
    P x := by
  refine Completion.induction_on x hc ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact hp a b
  | add a b h k => rw [Completion.coe_add]; exact ha _ _ h k

theorem ext_pair {x y : Product H}
    (h : ∀ u v, inner ℂ x (pair u v) = inner ℂ y (pair u v)) : x = y :=
  ext_inner_right ℂ (total_pair (P := fun z => inner ℂ x z = inner ℂ y z)
    (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b ha hb => by rw [inner_add_right,inner_add_right,ha,hb]) h)

theorem ext_rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : Product H →L[ℂ] F} (h : ∀ x y, a (pair x y) = b (pair x y)) : a = b :=
  ContinuousLinearMap.ext (total_pair (P := fun z => a z = b z)
    (isClosed_eq a.continuous b.continuous)
    (fun u v hu hv => by rw [map_add,map_add,hu,hv]) h)

def rep (a b : H →L[ℂ] H) : Product H →L[ℂ] Product H :=
  (TensorProduct.mapL a b).completion

theorem rep_pair (a b : H →L[ℂ] H) (x y : H) :
    rep a b (pair x y) = pair (a x) (b y) := by
  rw [rep,pair,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul]
  rfl

theorem rep_one : rep (1 : H →L[ℂ] H) 1 = 1 :=
  ext_rep fun x y => rep_pair 1 1 x y

theorem rep_mul (a b c d : H →L[ℂ] H) :
    rep a b * rep c d = rep (a*c) (b*d) := by
  apply ext_rep
  intro x y
  rw [mul_apply_eq_comp,rep_pair,rep_pair,rep_pair]
  rfl

theorem rep_star [CompleteSpace H] (a b : H →L[ℂ] H) :
    star (rep a b) = rep (star a) (star b) := by
  apply ext_rep
  intro x y
  apply ext_pair
  intro u v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    rep_pair,rep_pair,inner_pair,inner_pair,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
