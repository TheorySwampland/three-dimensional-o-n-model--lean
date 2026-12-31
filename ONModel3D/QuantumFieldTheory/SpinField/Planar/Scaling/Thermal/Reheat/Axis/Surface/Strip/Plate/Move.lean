module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Move
import Mathlib.Tactic.Ring

/-! # Moving ordinary and angled plates through complementary heat gaps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Realizes Gaps Bounded read total diagonal)
open Light.Slab.Tilt (Layer perm rot)
open Strip.Tilt (halfMap transfer)
open Matrix
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

variable {β : Length.Band} {N n b c d r h k l : ℕ} {a : ℤ} {p M P q : ℝ} {T D : ℕ+}

theorem Realizes.diagonal {F : (ZMod N → Layer l T D) → ℂ}
    {X : Matrix (Layer l T D) (Layer l T D) ℂ}
    (hf : Realizes (halfMap β l T D) a h F X) (u : ℤ) :
    Realizes (halfMap β l T D) (a+2*u) h (F ∘ Light.Slab.Plate.diagonal u)
      (perm l T D (-u) * X * perm l T D u) := by
  obtain ⟨f',he,rfl⟩ := hf
  refine ⟨fun t => f' (fun i => rot l T D u (t i)),fun x => ?_,?_⟩
  · rw [Function.comp_apply,he]
    apply congrArg f'
    funext i
    rw [Light.Slab.Plate.read,Light.Slab.Plate.read,Light.Slab.Plate.diagonal,Int.cast_add,← add_assoc,add_comm ((2*u:ℤ):ZMod N)]
  · rw [Strip.Tilt.perm_openPath,neg_neg,mul_assoc,← Tilt.perm_add,neg_add_cancel,
      Tilt.perm_zero,mul_one]

private theorem rotate_gaps (β : Length.Band) (X Y : Matrix (Layer l T D) (Layer l T D) ℂ)
    (u : ℤ) (v w : ℕ) (hv : (v:ℤ) = b+u) (hw : (w:ℤ) = c-u) :
    halfMap β l T D^(2*v) * ((perm l T D (-u)*X*perm l T D u) *
      (halfMap β l T D^(2*w)*Y)) =
      transfer β l T D^v * ((perm l T D b*X) * (transfer β l T D^w * (perm l T D c*Y))) := by
  simp only [Strip.Tilt.halfMap_even_pow,mul_assoc]
  rw [← mul_assoc (perm l T D v) (perm l T D (-u)),← Tilt.perm_add,
    show (v:ℤ)+ -u = b by omega,
    ((Strip.Tilt.transfer_commute_perm β l T D u).symm.pow_right w).left_comm,
    ← mul_assoc (perm l T D u) (perm l T D w),← Tilt.perm_add,
    show u+(w:ℤ) = c by omega]

/-- The longitudinal rotations cancel at the moving cut. Only fixed
unitaries remain at the two ends of the positive transfer powers. -/
theorem Gaps.angled [NeZero N] (hg : Gaps n d r b c q)
    (hT : (transfer β l T D ^ r).trace.re ≤ Real.exp (r*(2*p)))
    {F G : (ZMod N → Layer l T D) → ℂ}
    (h₁ : Bounded (halfMap β l T D) p a h F)
    (h₂ : Bounded (halfMap β l T D) p (a+h+2*c) k G)
    (hN : 2*b+h+2*c+k = N) (hP : N*p-P ≤ M)
    {Z : ℤ → ℂ}
    (hZ : ∀ j : ℤ, j.natAbs ≤ n →
      Z j = (Real.exp (-P):ℂ) * total (halfMap β l T D) ((F ∘ Light.Slab.Plate.diagonal (d*j)) * G)) :
    Samples n (Real.exp M) q Z := by
  obtain ⟨X,hf,hX⟩ := h₁
  obtain ⟨Y,he,hY⟩ := h₂
  have hx : ‖perm l T D b * X‖ ≤ Real.exp (h*p) := by
    rw [CStarRing.norm_mem_unitary_mul _ (Tilt.perm_unitary _ _ _ _)]
    exact hX
  have hy : ‖perm l T D c * Y‖ ≤ Real.exp (k*p) := by
    rw [CStarRing.norm_mem_unitary_mul _ (Tilt.perm_unitary _ _ _ _)]
    exact hY
  refine hg.samples (Strip.Tilt.transfer_pos β _ _ _) hT hx hy (a := P) ?_ ?_
  · refine le_trans (le_of_eq ?_) hP
    rw [← hN]
    push_cast
    ring
  · intro j hj v w _ _ hv hw hvw
    have hs := Realizes.two_gaps (Strip.Tilt.halfMap_ne_zero β _ _ _) (Realizes.diagonal hf (d*j)) he
      (u := 2*v) (v := 2*w) (by omega) (by omega)
    rw [hZ j hj,hs,rotate_gaps β X Y (d*j) v w hv hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
