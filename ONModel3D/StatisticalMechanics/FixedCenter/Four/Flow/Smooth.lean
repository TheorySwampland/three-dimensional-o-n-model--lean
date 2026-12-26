module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Extension
import Mathlib.Tactic

/-! The extended functions are smooth to the required order on each
spatial slice, uniformly for central records in a compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter Elliptic

theorem smooth_of_regular {Q I : Type} [TopologicalSpace Q] [Fintype I] [DecidableEq I]
    {f : Q → ℝ × State I → ℝ} {q : Q} {s : ℝ} (h : ∀ x, RegularAt f (q,s,x)) :
    ContDiff ℝ 1 (fun x => f q (s,x)) := by
  refine Stiffness.Mark.contDiff_succ_of_partial (n := 0)
    (D := fun j x => D j (fun y => f q (s,y)) x)
    (fun j x => (h x).coordinate j) (fun j => contDiff_zero.mpr ?_)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact ((h x).cont_space j).comp (f := fun y => (q,s,y)) (by fun_prop)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ) {q : Base N V E} {s : ℝ}
    (h : ∀ x, Valid G (q,s,x))

include h

theorem smooth_pressure : ContDiff ℝ 2 (cutPressure G t q s) :=
  Stiffness.Mark.contDiff_succ_of_partial (n := 1)
    (D := fun j x => Ito.grad (cutPressure G t q) s x j)
    (fun j x => ((h x).pressure_regular t).coordinate j)
    (fun j => smooth_of_regular fun x => (h x).gradient_regular t j)

theorem smooth_field (j : Index E) :
    ContDiff ℝ 1 (Ito.component (cutField G t q) j s) :=
  smooth_of_regular fun x => (h x).field_regular t j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
