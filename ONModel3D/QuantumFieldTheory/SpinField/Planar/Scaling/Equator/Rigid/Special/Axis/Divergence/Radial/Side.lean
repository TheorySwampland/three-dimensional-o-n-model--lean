module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Read
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Plane derivatives of an orbit are bounded operators applied to the same
orbit at an earlier time. Time derivatives therefore pass through them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter
open Probe (Clock)
open Local (cool cool_add cool_bound)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {f g : ℝ × Plane → E}

/-- The plane derivative after heat for the time d. -/
def slope (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (i : Fin 2) (d : ℝ) : E →L[ℂ] E :=
  deriv (fun h : ℝ => V (EuclideanSpace.single i h) * cool C d) 0

theorem Shifts.slope (hV : Shifts C V) (i : Fin 2) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun h : ℝ => V (EuclideanSpace.single i h) * cool C d) (slope C V i d) 0 :=
  (((hV.smooth i d hd).differentiable (by simp)) 0).hasDerivAt

theorem Orbit.side (hf : Orbit C V f) (hV : Shifts C V) (i : Fin 2) {d : ℝ} (hd : 0 < d)
    {q : ℝ × Plane} (hq : d < q.1) :
    HasDerivAt (fun h : ℝ => f (q.1,q.2+EuclideanSpace.single i h))
      (V q.2 (slope C V i d (f (q.1-d,0)))) 0 := by
  let T : (E →L[ℂ] E) →L[ℝ] E := ((V q.2).comp (ContinuousLinearMap.apply ℂ E (f (q.1-d,0)))).restrictScalars ℝ
  have hs : HasDerivAt (fun h : ℝ => T (V (EuclideanSpace.single i h) * cool C d)) (T (slope C V i d)) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 (hV.slope i hd)
  refine hs.congr_of_eventuallyEq (.of_forall fun r => ?_)
  have hm := hf.moves (q.1-d,0) (sub_pos.mpr hq) d hd.le (q.2+EuclideanSpace.single i r)
  rw [sub_add_cancel,zero_add,hV.add] at hm
  exact hm

/-- Derivatives at the origin of the parameter give derivatives everywhere. -/
theorem slide {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → F} {v : F} {s : ℝ}
    (h : HasDerivAt (fun r : ℝ => u (s+r)) v 0) : HasDerivAt u v s := by
  have hh : HasDerivAt (fun r : ℝ => u (s+r)) v (s-s) := by rwa [sub_self]
  have := hh.scomp (𝕜' := ℝ) s (h := fun r : ℝ => r-s) ((hasDerivAt_id s).sub_const s)
  rw [one_smul] at this
  refine this.congr_of_eventuallyEq (.of_forall fun r => ?_)
  change u r = u (s+(r-s))
  rw [add_sub_cancel]

theorem Orbit.time (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {q : ℝ × Plane}
    (hq : q ∈ upper) : ∃ v, HasDerivAt (fun r : ℝ => f (q.1+r,q.2)) v 0 := by
  have hs : DifferentiableAt ℝ f q :=
    ((hf.smooth h hV).contDiffAt (upper_open.mem_nhds hq)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun r : ℝ => (q.1+r,q.2)) 0 := by fun_prop
  have hs' : DifferentiableAt ℝ f (q.1+0,q.2) := by rwa [add_zero]
  exact ⟨_,(hs'.comp (0:ℝ) hc).hasDerivAt⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
