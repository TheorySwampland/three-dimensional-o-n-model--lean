module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Chart
import Mathlib.Tactic

/-! Coordinate and time derivatives of regular families on a space-time
slice. Here a partial derivative is represented as a one-variable derivative
along a coordinate replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Elliptic
open scoped Topology

variable {Q I : Type} [TopologicalSpace Q] [Fintype I] [DecidableEq I]
    {p : Q × ℝ × State I} {f : Q → ℝ × State I → ℝ}

namespace RegularAt

variable (h : RegularAt f p)
include h

omit [DecidableEq I] in
theorem time :
    HasDerivAt (fun r => f p.1 (r,p.2.2)) (fderiv ℝ (f p.1) p.2 (1,0)) p.2.1 :=
  h.differentiable.hasFDerivAt.comp_hasDerivAt_of_eq p.2.1
    ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const _ p.2.2)) rfl

omit [DecidableEq I] in
theorem spatial :
    HasFDerivAt (fun y => f p.1 (p.2.1,y))
      ((fderiv ℝ (f p.1) p.2).comp (.inr ℝ ℝ _)) p.2.2 := by
  have hh : HasFDerivAt (fun y => (p.2.1,y))
      (ContinuousLinearMap.inr ℝ ℝ (State I)) p.2.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact h.differentiable.hasFDerivAt.comp (f := fun y => (p.2.1,y)) p.2.2 hh

theorem coordinate (j : I) :
    HasDerivAt (fun r => f p.1 (p.2.1, Function.update p.2.2 j r))
      (D j (fun y => f p.1 (p.2.1,y)) p.2.2) (p.2.2 j) := by
  exact h.spatial.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
    (hasDerivAt_update p.2.2 j _) (Function.update_eq_self j p.2.2).symm

omit [DecidableEq I] in
theorem cont_time :
    ContinuousAt (fun z : Q × ℝ × State I => deriv (fun r => f z.1 (r,z.2.2)) z.2.1) p := by
  refine (h.slope (1,0)).congr ?_
  filter_upwards [h.diff] with z hz
  exact (hz.hasFDerivAt.comp_hasDerivAt_of_eq z.2.1
    ((hasDerivAt_id' z.2.1).prodMk (hasDerivAt_const _ z.2.2)) rfl).deriv.symm

theorem cont_space (j : I) :
    ContinuousAt (fun z : Q × ℝ × State I => D j (fun y => f z.1 (z.2.1,y)) z.2.2) p := by
  refine (h.slope (0,Pi.single j 1)).congr ?_
  filter_upwards [h.diff] with z hz
  have hh : HasFDerivAt (fun y => (z.2.1,y))
      (ContinuousLinearMap.inr ℝ ℝ (State I)) z.2.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := hz.hasFDerivAt.comp (f := fun y => (z.2.1,y)) z.2.2 hh
  exact congrArg (fun L : State I →L[ℝ] ℝ => L (Pi.single j 1)) he.fderiv.symm

end RegularAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
