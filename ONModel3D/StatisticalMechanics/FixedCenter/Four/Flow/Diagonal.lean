module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Gradient
import Mathlib.Tactic

/-! The diagonal Hessian and the diagonal derivative of the backward
field have the same radial form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Function Filter
open Leaf (Side partialD secondD)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) (q : Base N V E)

def angular (s : ℝ) := Leaf.gain G.u G.v (G.amp q true) t s

def velocity (s : ℝ) (i : Side E) (R : Side E → ℝ) :=
  Leaf.z G.u G.v (G.amp q true) t s R i

variable {s : ℝ} {x : Space E} (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true))

include hs hT

theorem hessian_true (i : Side E) (l : Fin 2) :
    let T := G.T q s x true
    let e := part (unit G q s x i) l
    Ito.hess (pressure G t q) s x (axis i l) (axis i l) =
      (1 - e^2) / T i * partialD (angular G t q s) T i +
      e^2 * secondD (angular G t q s) T i := by
  intro T e
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  have hd := (hi.regular_gradient t (axis i l)).coordinate (axis i l)
  have hr := unit_radial_derivative G q (hT i) l
    (Leaf.second_gain G.u G.v (amp_nonneg G q) t hs hT i).self
  refine hd.unique (hr.congr_of_eventuallyEq ?_)
  filter_upwards [inside_update G q hs hT (axis i l)] with r hr
  exact gradient_true G t q hs hr.2 i l

theorem hessian_false (i : Side E) (l : Fin 2) :
    Ito.hess (pressure G t q) s x ((i,false),l) ((i,false),l) = 0 := by
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  let j : Index E := ((i,false),l)
  have hd := (hi.regular_gradient t j).coordinate j
  refine hd.unique ((hasDerivAt_const (x j) 0).congr_of_eventuallyEq ?_)
  filter_upwards [inside_update G q hs hT j] with r hr
  exact gradient_false G t q hs hr.2 i l

theorem jacobian_true (i : Side E) (l : Fin 2) :
    let T := G.T q s x true
    let e := part (unit G q s x i) l
    Ito.jac (backward G t q) s x (axis i l) (axis i l) =
      (1 - e^2) / T i * velocity G t q s i T +
      e^2 * partialD (velocity G t q s i) T i := by
  intro T e
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  have hd := (hi.regular_backward t (axis i l)).coordinate (axis i l)
  exact hd.unique (unit_radial_derivative G q (hT i) l
    (Leaf.partial_z G.u G.v (amp_nonneg G q) t hs hT i).self)

theorem jacobian_false (i : Side E) (l : Fin 2) :
    Ito.jac (backward G t q) s x ((i,false),l) ((i,false),l) = 0 := by
  have hi : Inside G (q,s,x) := ⟨hs,hT⟩
  let j : Index E := ((i,false),l)
  exact ((hi.regular_backward t j).coordinate j).unique (hasDerivAt_const _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
