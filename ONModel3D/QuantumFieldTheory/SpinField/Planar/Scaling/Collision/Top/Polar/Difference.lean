module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Divisibility.Expansion

/-! Vanishing higher powers in the direction x - y imply the exact
quadratic interpolation of the two-label moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)
open Stable (eval eval_zero eval_succ)

variable {I : Type} {F : Stable.Data I} {n : List I} {x y z : I} {d i j : ℕ}

/-- j factors of x-y and i factors of x, with every other slot at y. -/
private noncomputable def mixed (F : Stable.Data I) (n : List I) (x y z : I)
    (d j i : ℕ) : ℝ :=
  (eval F ![x,y,z] ![1,-1,0] (replicate i x ++ replicate (d+1-j-i) y) n j).re

private theorem mixed_zero (z : I) :
    mixed F n x y z d 0 i = D F n x y d i := by
  simp only [mixed,eval_zero,D,Nat.sub_zero]

private theorem mixed_succ (hs : Stable.Symmetric F) (h : j+i ≤ d) :
    mixed F n x y z d (j+1) i =
      mixed F n x y z d j (i+1) - mixed F n x y z d j i := by
  let r := d+1-(j+1)-i
  have he : d+1-j-(i+1) = r := by unfold r; omega
  have hy : d+1-j-i = r+1 := by unfold r; omega
  have hp : (y :: (replicate i x ++ replicate r y)).Perm
      (replicate i x ++ replicate (r+1) y) := List.perm_middle.symm
  unfold mixed
  rw [eval_succ hs,Fin.sum_univ_three,he,hy]
  change ((1:ℂ) * _ + (-1) * _ + 0 * _).re = _
  simp only [one_mul,neg_one_mul,zero_mul,add_zero,← sub_eq_add_neg,Complex.sub_re]
  exact congrArg (_ - ·) (congrArg Complex.re (Stable.eval_perm hs _ _ hp _ _))

private theorem Divides.high (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hj : 3 ≤ j) (hi : j+i ≤ d+1) :
    mixed F n x y z d j i = 0 := by
  induction i generalizing j with
  | zero =>
    have hg := h ![1,-1,0] (by simp [Fin.sum_univ_three]) hj (by omega)
    have he : (fun i => ((![1,-1,0] i : ℝ) : ℂ)) = ![1,-1,0] := by
      funext i
      fin_cases i <;> simp
    rw [he] at hg
    simpa [mixed] using congrArg Complex.re hg
  | succ i ih =>
    have hm := mixed_succ (F := F) (n := n) (x := x) (y := y) (z := z) (j := j)
      (i := i) (d := d) hs (by omega)
    rw [ih (j := j+1) (by omega) (by omega), ih hj (by omega), sub_zero] at hm
    exact hm.symm

private theorem Divides.second (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hi : 2+i ≤ d+1) :
    mixed F n x y z d 2 i = mixed F n x y z d 2 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hm := mixed_succ (F := F) (n := n) (x := x) (y := y) (z := z) (j := 2)
      (i := i) (d := d) hs (by omega)
    rw [h.high hs (by decide) (by omega)] at hm
    exact (sub_eq_zero.mp hm.symm).trans (ih (by omega))

private theorem Divides.first (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hi : 1+i ≤ d+1) :
    mixed F n x y z d 1 i = mixed F n x y z d 1 0 + i * mixed F n x y z d 2 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hm := mixed_succ (F := F) (n := n) (x := x) (y := y) (z := z) (j := 1)
      (i := i) (d := d) hs (by omega)
    rw [h.second hs (by omega), ih (by omega)] at hm
    rw [Nat.cast_succ]
    linarith only [hm]

private theorem Divides.quadratic (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hy : F (replicate (d+1) y) n = 0) (hi : i ≤ d+1) :
    D F n x y d i = i * D F n x y d 1 +
      i * ((i:ℝ)-1) / 2 * mixed F n x y z d 2 0 := by
  have hz : D F n x y d 0 = 0 := by simp [D,hy]
  have h₁ := mixed_succ (F := F) (n := n) (x := x) (y := y) (z := z) (j := 0)
    (i := 0) (d := d) hs (by omega)
  rw [mixed_zero,mixed_zero,hz,sub_zero] at h₁
  induction i with
  | zero => simp [hz]
  | succ i ih =>
    have hm := mixed_succ (F := F) (n := n) (x := x) (y := y) (z := z) (j := 0)
      (i := i) (d := d) hs (by omega)
    rw [mixed_zero,mixed_zero,h.first hs (by omega),h₁,ih (by omega)] at hm
    rw [Nat.cast_succ]
    linarith only [hm]

/-- The endpoint condition at x fixes the second difference. -/
private theorem Divides.curvature (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0) :
    mixed F n x y z d 2 0 = -(2 / d) * D F n x y d 1 := by
  have he := h.quadratic hs hy le_rfl
  have hz : D F n x y d (d+1) = 0 := by simp [D,hx]
  rw [hz,Nat.cast_succ] at he
  have ha : 2 * D F n x y d 1 + d * mixed F n x y z d 2 0 = 0 := by
    apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
    linarith only [he]
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  linarith only [ha]

/-- The two-cluster formula of kelvin/top.md (5). -/
theorem Divides.formula (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0)
    (i : ℕ) (hi : i ≤ d+1) :
    D F n x y d i = (i:ℝ) * ((d:ℝ) + 1 - i) / d * D F n x y d 1 := by
  rw [h.quadratic hs hy hi,h.curvature hs hd hx hy]
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

theorem D_last (F : Stable.Data I) (n : List I) (x y : I) (d : ℕ) :
    D F n x y d d = K F n x y d := by
  simp [D,K]

theorem D_one (hs : Stable.Symmetric F) (n : List I) (x y : I) (d : ℕ) :
    D F n x y d 1 = K F n y x d := by
  rw [D,K,Nat.add_sub_cancel]
  exact congrArg Complex.re (hs.perm List.perm_append_comm (List.Perm.refl n))

/-- Interchanging the singleton and the repeated label preserves K. -/
theorem Divides.symm (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0) :
    K F n x y d = K F n y x d := by
  rw [← D_last, ← D_one hs,h.formula hs hd hx hy d (by omega)]
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [add_sub_cancel_left,mul_one,div_self hp.ne',one_mul]

theorem Divides.formula_K (h : Divides F n x y z d) (hs : Stable.Symmetric F)
    (hd : 2 ≤ d) (hx : F (replicate (d+1) x) n = 0) (hy : F (replicate (d+1) y) n = 0)
    (i : ℕ) (hi : i ≤ d+1) :
    D F n x y d i = (i:ℝ) * ((d:ℝ) + 1 - i) / d * K F n x y d := by
  rw [h.formula hs hd hx hy i hi,D_one hs,h.symm hs hd hx hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top
