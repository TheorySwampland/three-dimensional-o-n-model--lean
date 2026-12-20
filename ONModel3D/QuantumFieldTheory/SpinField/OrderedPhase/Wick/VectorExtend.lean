module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Moments
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! First extend the identity in all scalar tests by density, with the
directions fixed. Then expand the vector tests in spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest componentTest projectTest sum_component_project)

theorem eq_zero_of_readings {N : ℕ+} {n : ℕ}
    (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (hF : Continuous F)
    (h : ∀ (a : Fin n → SpinSpace N) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport (⇑(f i))) → F (readings a f) = 0)
    (v : Fin n → SpinTest N) : F v = 0 := by
  have hd := dense_pi (α := fun _ : Fin n => RealTest)
    (s := fun _ => {f : RealTest | HasCompactSupport (⇑f)})
    Set.univ (fun _ _ => SchwartzMap.dense_hasCompactSupport)
  have hread (a : Fin n → SpinSpace N) (f : Fin n → RealTest) : F (readings a f) = 0 := by
    have hc : Continuous (readings a) :=
      continuous_pi fun i => (directionTest (a i)).continuous.comp (continuous_apply i)
    exact hd.induction (P := fun g => F (readings a g) = 0)
      (fun g hg => h a g fun i => hg i (Set.mem_univ _))
      (isClosed_eq (hF.comp hc) continuous_const) f
  let g (i : Fin n) (k : Fin N) := componentTest k (projectTest k (v i))
  have hv : v = fun i => ∑ k, g i k := funext fun i => (sum_component_project (v i)).symm
  rw [hv,F.map_sum g]
  refine Finset.sum_eq_zero fun r _ => ?_
  exact hread (fun i => EuclideanSpace.single (r i) 1) (fun i => projectTest (r i) (v i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
