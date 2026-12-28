module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive forms on the algebraic insertion space
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

theorem Positive.nonneg (h : Positive B) (x : W) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (h.pos x hx).le

theorem Positive.zero (h : Positive B) (hx : B x x = 0) : x = 0 :=
  by_contra fun hn => (h.pos x hn).ne' hx

theorem Positive.cauchy (h : Positive B) (x y : W) : B x y ^ 2 ≤ B x x * B y y := by
  by_cases hx : x = 0
  · simp [hx]
  have hq := h.nonneg (B x x • y - B x y • x)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    h.symm y x] at hq
  apply le_of_mul_le_mul_left _ (h.pos x hx)
  linarith only [hq]

namespace Action

theorem Radial.reverse (hb : A.Radial B) (i : Fin 3) (x y : W) :
    B (A.K i x) y = B x (A.P i y) := by
  rw [hb.symm,hb.symm x,hb.adj]

theorem Radial.commutator (hb : A.Radial B) (i j : Fin 3) (x y : W) :
    B (A.K i (A.P j x) - A.P j (A.K i x)) y =
      B x (A.K j (A.P i y) - A.P i (A.K j y)) := by
  rw [map_sub,LinearMap.sub_apply,hb.reverse,hb.adj,hb.adj,hb.reverse,map_sub]


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
