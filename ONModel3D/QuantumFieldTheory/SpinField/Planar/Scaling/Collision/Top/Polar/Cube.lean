module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Step

/-! Polarize the cubic in two independent differences of labels. This
moves the marked label in a second difference without changing its value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)
open Stable (eval eval_zero eval_succ)

variable {I : Type} {F : Stable.Data I} {n : List I} {x y z : I} {d i j : ℕ}

private noncomputable def power (F : Stable.Data I) (n : List I) (x y z : I)
    (a b c : ℝ) (r : List I) (j : ℕ) : ℝ :=
  (eval F ![x,y,z] ![(a:ℂ),b,c] r n j).re

private theorem power_succ (hs : Stable.Symmetric F) {a b c : ℝ} {r : List I} :
    power F n x y z a b c r (j+1) =
      a * power F n x y z a b c (x::r) j + b * power F n x y z a b c (y::r) j +
      c * power F n x y z a b c (z::r) j := by
  unfold power
  rw [eval_succ hs,Fin.sum_univ_three]
  simp [Complex.mul_re]

private theorem power_zero {a b c : ℝ} {r : List I} :
    power F n x y z a b c r 0 = (F r n).re := by
  rw [power,eval_zero]

private theorem Divides.cube (h : Divides F n x y z d) (hd : 2 ≤ d)
    (a b c : ℝ) (ht : a + b + c = 0) :
    power F n x y z a b c (replicate (d-2) y) 3 = 0 := by
  have he := h ![a,b,c] (by simpa [Fin.sum_univ_three] using ht) (j := 3) le_rfl (by omega)
  have hg : (fun i => ((![a,b,c] i : ℝ) : ℂ)) = ![(a:ℂ),b,c] := by
    funext i
    fin_cases i <;> rfl
  rw [hg, show d+1-3=d-2 by omega] at he
  exact congrArg Complex.re he

/-- In the difference of the first two cubes the terms with two
occurrences of z-y cancel. The third cube removes the remaining pure
term, leaving six times the mixed third difference. -/
private theorem Divides.third (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) :
    let r := replicate (d-2) y
    2 * (F (x::y::z::r) n).re - (F (y::y::z::r) n).re - (F (x::x::z::r) n).re =
      2 * (F (x::y::y::r) n).re - (F (y::y::y::r) n).re - (F (x::x::y::r) n).re := by
  intro r
  have h₁ := h.cube hd 1 (-2) 1 (by norm_num)
  have h₂ := h.cube hd 1 0 (-1) (by norm_num)
  have h₃ := h.cube hd 0 (-1) 1 (by norm_num)
  have left (a b c : I) : (F (b::a::c::r) n).re = (F (a::b::c::r) n).re :=
    congrArg Complex.re (hs.perm (.swap a b _) (List.Perm.refl n))
  have right (a b c : I) : (F (a::c::b::r) n).re = (F (a::b::c::r) n).re :=
    congrArg Complex.re (hs.perm (.cons a (.swap b c _)) (List.Perm.refl n))
  simp only [power_succ hs,power_zero,zero_mul,one_mul,add_zero,zero_add,neg_one_mul] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃, right x x y, left x y x, left x y y, right y x y,
    right x x z, left x z x, right x y z, left x y z, right y x z, left x z y, left y z x,
    right y y z, left y z y]

private theorem marked_drop (hs : Stable.Symmetric F) (hd : 2 ≤ d) (hi : i ≤ 2) :
    marked F n x y z d i =
      (F (replicate i x ++ replicate (2-i) y ++ z :: replicate (d-2) y) n).re := by
  rw [marked, show d-i = (2-i)+(d-2) by omega, ← List.replicate_append_replicate,
    ← List.append_assoc,List.append_assoc _ (replicate (d-2) y)]
  refine congrArg Complex.re (hs.perm (List.Perm.append_left _ ?_) (List.Perm.refl _))
  simpa only [List.append_nil] using
    (List.perm_middle (l₁ := replicate (d-2) y) (a := z) (l₂ := []))

theorem marked_y (F : Stable.Data I) (n : List I) (x y : I) (hi : i ≤ d) :
    marked F n x y y d i = D F n x y d i := by
  rw [marked,D,show d+1-i = (d-i)+1 by omega,List.replicate_succ',List.append_assoc]

/-- The second difference does not see whether the marked slot
is labelled z or y. -/
theorem Divides.replace (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) :
    2 * marked F n x y z d 1 - marked F n x y z d 0 - marked F n x y z d 2 =
      2 * D F n x y d 1 - D F n x y d 0 - D F n x y d 2 := by
  rw [← marked_y _ _ _ _ (by omega : 1 ≤ d), ← marked_y _ _ _ _ (by omega : 0 ≤ d),
    ← marked_y _ _ _ _ hd]
  simp only [marked_drop hs hd (by decide : 0 ≤ 2),
    marked_drop hs hd (by decide : 1 ≤ 2),marked_drop hs hd le_rfl]
  exact h.third hs hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
