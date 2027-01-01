module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Removal
import Mathlib.Tactic.FinCases

/-! The subtraction of one unit of energy costs at most one unit of spin, including when an additional invariant subspace is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


variable {W : Submodule ℝ E}
    (hx : ∀ x ∈ W, A.X x ∈ W)
    (hy : ∀ x ∈ W, A.Y x ∈ W)
    (hz : ∀ x ∈ W, A.Z x ∈ W)
include hx hy hz

theorem coupled (x : Space E) (h : x ∈ coordinates W) :
    -(K A x) ∈ coordinates W := by
  have hm := mem_coordinates.mp h
  have hl : L A x ∈ coordinates W := by
    refine mem_coordinates.mpr fun i => ?_
    fin_cases i
    · exact W.add_mem (hx _ (hm 1)) (hy _ (hm 2))
    · exact W.sub_mem (hz _ (hm 2)) (hx _ (hm 0))
    exact W.sub_mem (W.neg_mem (hy _ (hm 0))) (hz _ (hm 1))
  exact (coordinates W).neg_mem ((coordinates W).add_mem hl h)

theorem descend {x : Space E} (hs : 0 < s) (hw : ∀ i, x i ∈ W)
    (he : (action A).C x = weight s • x)
    (hzero : ∀ t ∈ ({s-1,s,s+1} : Set ℝ), ∀ v ∈ W, A.C v = weight t • v → v = 0) :
    x = 0 := by
  refine (adjacent A).rev.zero (W := coordinates W) (coupled A hx hy hz) hs
    (mem_coordinates.mpr hw) he ?_
  intro t ht v hv hc
  refine PiLp.ext fun i => hzero t ht _ (mem_coordinates.mp hv i) ?_
  exact congrArg (fun w : Space E => w i) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
