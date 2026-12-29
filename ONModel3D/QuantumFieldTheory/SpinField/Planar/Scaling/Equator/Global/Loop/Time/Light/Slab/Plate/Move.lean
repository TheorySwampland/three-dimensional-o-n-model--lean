module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Gaps
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Repeat.Power
import Mathlib.Tactic.Ring

/-! # Moving ordinary and angled plates through complementary heat gaps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


variable {I : Type*} {N n b c d r h k : ℕ} {a : ℤ} {p M P q : ℝ}

/-- Translate a periodic path by an integer number of steps. -/
def advance (u : ℤ) (x : ZMod N → I) (t : ZMod N) := x ((u : ZMod N)+t)

theorem read_advance (x : ZMod N → I) (u a : ℤ) (h : ℕ) :
    read (advance u x) a h = read x (a+u) h := by
  funext i
  rw [read,read,advance,Int.cast_add,← add_assoc,add_comm (u:ZMod N)]

variable [Fintype I] [DecidableEq I] {A K : Matrix I I ℂ} {f g : (ZMod N → I) → ℂ}

theorem Realizes.advance (hX : Realizes K a h f A) (u : ℤ) :
    Realizes K (a+u) h (f ∘ Plate.advance u) A := by
  obtain ⟨F,hf,hF⟩ := hX
  refine ⟨F,fun x => ?_,hF⟩
  rw [Function.comp_apply,hf,read_advance]

/-- Move an ordinary time window. The two gaps absorb the displacement
without changing the matrix on either occupied interval. -/
theorem Gaps.ordinary [NeZero N] (hg : Gaps n d r b c q)
    (hK : ∀ i j, K i j ≠ 0) (hp : K.PosSemidef)
    (hT : (K^r).trace.re ≤ Real.exp (r*p))
    (h₁ : Bounded K p a h f) (h₂ : Bounded K p (a+h+c) k g)
    (hN : b+h+c+k = N) (hP : N*p-P ≤ M)
    {Z : ℤ → ℂ}
    (hZ : ∀ j : ℤ, j.natAbs ≤ n →
      Z j = (Real.exp (-P):ℂ) * total K ((f ∘ advance (d*j)) * g)) :
    Samples n (Real.exp M) q Z := by
  obtain ⟨A,hf,hA⟩ := h₁
  obtain ⟨B,hg',hB⟩ := h₂
  refine hg.samples hp hT hA hB (a := P) ?_ ?_
  · refine le_trans (le_of_eq ?_) hP
    rw [← hN]
    push_cast
    ring
  · intro j hj u v _ _ _ hv he
    rw [hZ j hj]
    exact congrArg ((Real.exp (-P):ℂ) * ·)
      (Realizes.two_gaps hK (hf.advance (d*j)) hg' (u := u) (v := v) (by omega) (by omega))

open Slab.Tilt (Layer halfMap transfer perm rot)

variable {l : ℕ} {T D : ℕ+}

/-- Equal integer displacements along time and a spatial axis move
the angled coordinate by twice as much and rotate its longitudinal row. -/
def diagonal (u : ℤ) (x : ZMod N → Layer l T D) (t : ZMod N) : Layer l T D :=
  rot l T D u (x (((2*u:ℤ):ZMod N)+t))

theorem Realizes.diagonal {F : (ZMod N → Layer l T D) → ℂ}
    {X : Matrix (Layer l T D) (Layer l T D) ℂ}
    (hf : Realizes (halfMap l T D) a h F X) (u : ℤ) :
    Realizes (halfMap l T D) (a+2*u) h (F ∘ Plate.diagonal u)
      (perm l T D (-u) * X * perm l T D u) := by
  obtain ⟨f',he,rfl⟩ := hf
  refine ⟨fun t => f' (fun i => rot l T D u (t i)),fun x => ?_,?_⟩
  · rw [Function.comp_apply,he]
    apply congrArg f'
    funext i
    rw [read,read,Plate.diagonal,Int.cast_add,← add_assoc,add_comm ((2*u:ℤ):ZMod N)]
  · rw [Tilt.perm_openPath,neg_neg,mul_assoc,← Tilt.perm_add,neg_add_cancel,
      Tilt.perm_zero,mul_one]

private theorem rotate_gaps (X Y : Matrix (Layer l T D) (Layer l T D) ℂ)
    (u : ℤ) (v w : ℕ) (hv : (v:ℤ) = b+u) (hw : (w:ℤ) = c-u) :
    halfMap l T D^(2*v) * ((perm l T D (-u)*X*perm l T D u) *
      (halfMap l T D^(2*w)*Y)) =
      transfer l T D^v * ((perm l T D b*X) * (transfer l T D^w * (perm l T D c*Y))) := by
  simp only [Tilt.halfMap_even_pow,mul_assoc]
  rw [← mul_assoc (perm l T D v) (perm l T D (-u)),← Tilt.perm_add,
    show (v:ℤ)+ -u = b by omega,
    ((Tilt.transfer_commute_perm l T D u).symm.pow_right w).left_comm,
    ← mul_assoc (perm l T D u) (perm l T D w),← Tilt.perm_add,
    show u+(w:ℤ) = c by omega]

/-- The longitudinal rotations cancel at the moving cut. Only fixed
unitaries remain at the two ends of the positive transfer powers. -/
theorem Gaps.angled [NeZero N] (hg : Gaps n d r b c q)
    (hT : (transfer l T D ^ r).trace.re ≤ Real.exp (r*(2*p)))
    {F G : (ZMod N → Layer l T D) → ℂ}
    (h₁ : Bounded (halfMap l T D) p a h F)
    (h₂ : Bounded (halfMap l T D) p (a+h+2*c) k G)
    (hN : 2*b+h+2*c+k = N) (hP : N*p-P ≤ M)
    {Z : ℤ → ℂ}
    (hZ : ∀ j : ℤ, j.natAbs ≤ n →
      Z j = (Real.exp (-P):ℂ) * total (halfMap l T D) ((F ∘ diagonal (d*j)) * G)) :
    Samples n (Real.exp M) q Z := by
  obtain ⟨X,hf,hX⟩ := h₁
  obtain ⟨Y,he,hY⟩ := h₂
  have hx : ‖perm l T D b * X‖ ≤ Real.exp (h*p) := by
    rw [CStarRing.norm_mem_unitary_mul _ (Tilt.perm_unitary _ _ _ _)]
    exact hX
  have hy : ‖perm l T D c * Y‖ ≤ Real.exp (k*p) := by
    rw [CStarRing.norm_mem_unitary_mul _ (Tilt.perm_unitary _ _ _ _)]
    exact hY
  refine hg.samples (Tilt.transfer_pos _ _ _) hT hx hy (a := P) ?_ ?_
  · refine le_trans (le_of_eq ?_) hP
    rw [← hN]
    push_cast
    ring
  · intro j hj v w _ _ hv hw hvw
    have hs := Realizes.two_gaps (Tilt.halfMap_ne_zero _ _ _) (hf.diagonal (d*j)) he
      (u := 2*v) (v := 2*w) (by omega) (by omega)
    rw [hZ j hj,hs,rotate_gaps X Y (d*j) v w hv hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
