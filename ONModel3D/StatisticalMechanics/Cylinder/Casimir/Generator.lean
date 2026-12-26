module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Extension

/-! Uniqueness of the orbit derivative gives complex linearity in
the vector, even though the extension only used real matrix variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

namespace Regular

variable (h : Regular R)

theorem orbit (hij : i ≠ j) (v : Carrier d) :
    HasDerivAt (fun t => R (rot hij t) v) (h.differential v (gen i j)) 0 :=
  h.path v (rot_zero hij) (plane_deriv hij)

def generator (i j : Fin N) : Module.End ℂ (Carrier d) where
  toFun v := h.differential v (gen i j)
  map_add' x y := by
    by_cases hij : i = j
    · subst j; simp [gen_self]
    refine (h.orbit hij (x+y)).unique ?_
    simpa only [map_add] using (h.orbit hij x).fun_add (h.orbit hij y)
  map_smul' c x := by
    by_cases hij : i = j
    · subst j; simp [gen_self]
    refine (h.orbit hij (c • x)).unique ?_
    simpa only [map_smul, RingHom.id_apply] using (h.orbit hij x).fun_const_smul c

theorem generator_apply (i j : Fin N) (v : Carrier d) :
    h.generator i j v = h.differential v (gen i j) := rfl

theorem generator_self (i : Fin N) : h.generator i i = 0 := by
  apply LinearMap.ext
  intro x
  rw [generator_apply, gen_self, map_zero, LinearMap.zero_apply]

theorem generator_swap (i j : Fin N) : h.generator j i = -h.generator i j := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.neg_apply, generator_apply, generator_apply, gen_swap, map_neg]

theorem generator_deriv (hij : i ≠ j) (v : Carrier d) (s : ℝ) :
    HasDerivAt (fun t => R (rot hij t) v) (h.generator i j (R (rot hij s) v)) s := by
  have hh := h.orbit hij (R (rot hij s) v)
  have ht := (hasDerivAt_id' s).sub_const s
  have he := hh.scomp_of_eq s ht (sub_self s).symm
  rw [one_smul] at he
  refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, ← mul_apply_eq_comp, ← map_mul, ← rot_add, sub_add_cancel]

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
