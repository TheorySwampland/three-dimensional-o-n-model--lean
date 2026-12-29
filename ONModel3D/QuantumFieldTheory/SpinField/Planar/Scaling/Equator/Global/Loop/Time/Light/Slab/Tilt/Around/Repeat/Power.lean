module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Repeating a block of angled transfer steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics.Cylinder Matrix

variable (n : ℕ) (L b : ℕ+)

theorem halfMap_ne_zero (x y : Layer n L b) : halfMap n L b x y ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hw (a : Angular.Bits n) : 0 < w n a :=
    Real.sqrt_pos.2 (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have he (a c : Angular.Bits n) : 0 < edge n a c := Real.exp_pos _
  have hv (v : Layer n L b) : 0 < Skew.vertical (w n) (edge n) v :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => mul_pos (hw _) (he _ _)
  have ha : 0 < Skew.across (edge n) x y :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => mul_pos (he _ _) (he _ _)
  exact (mul_pos (mul_pos (hv x) (hv y)) (pow_pos ha 2)).ne'

/-- A full turn is the identity on each layer. -/
theorem perm_period : perm n L b (-(L.val : ℤ)) = 1 := by
  have hs : rowShift L (-(L.val : ℤ)) = 0 := by
    simp only [rowShift, Int.cast_neg, Int.cast_natCast, ZMod.natCast_self, neg_zero, map_zero]
  have hr (x : Layer n L b) : rot n L b (-(L.val : ℤ)) x = x := by
    funext j z
    simp only [rot_apply, hs, sub_zero]
  ext x y
  rw [perm_apply, hr, Matrix.one_apply]

variable (h : ℕ)

/-- Multiply the two observables on a block of `h+h` steps. -/
def blockMark (f : (Fin (h+1) → Layer n L b) → ℂ)
    (z : Fin (h+h+1) → Layer n L b) : ℂ :=
  f (fun j => z ⟨j.val, by omega⟩) *
    flip n L b h f (fun j => z ⟨h+j.val, by omega⟩)

/-- Repeat an observable with the rotation induced by its position
in the concatenated path. -/
def repeatedBlock (F : (Fin (h+h+1) → Layer n L b) → ℂ) (p : ℕ)
    (z : Fin ((h+h)*p+1) → Layer n L b) : ℂ :=
  ∏ i : Fin p, F (fun j => rot n L b ((i.val : ℤ)*(h : ℤ)) (z ⟨(h+h)*i.val+j.val, by
    have hi := Nat.mul_le_mul_left (h+h) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at hi
    omega⟩))

/-- Each copy of a block leaves one rotation at its right endpoint.
Moving those rotations past the later copies produces the rotated block observables. -/
theorem repeat_block (F : (Fin (h+h+1) → Layer n L b) → ℂ) (p : ℕ) :
    (Chess.openPath (halfMap n L b) (h+h) F * perm n L b (-(h : ℤ))) ^ p =
      Chess.openPath (halfMap n L b) ((h+h)*p) (repeatedBlock n L b h F p) *
        perm n L b (-((p : ℤ)*(h : ℤ))) := by
  induction p with
  | zero =>
    have hf : repeatedBlock n L b h F 0 = fun _ => 1 := by
      funext z
      simp [repeatedBlock]
    simp [hf, Chess.openPath_blank (halfMap n L b) 0 (halfMap_ne_zero n L b)]
  | succ p ih =>
    let M := Chess.openPath (halfMap n L b) ((h+h)*p) (repeatedBlock n L b h F p)
    let N := Chess.openPath (halfMap n L b) (h+h) F
    let a : ℤ := (p : ℤ)*(h : ℤ)
    let F' (z : Fin (h+h+1) → Layer n L b) := F (fun j => rot n L b a (z j))
    have hshift : perm n L b (-a) * N =
        Chess.openPath (halfMap n L b) (h+h) F' * perm n L b (-a) := by
      simpa only [N, F', neg_neg] using perm_openPath n L b (-a) (h+h) F
    have ha : -a + -(h : ℤ) = -(((p+1 : ℕ) : ℤ)*(h : ℤ)) := by
      rw [Nat.cast_succ]
      dsimp only [a]
      ring
    rw [pow_succ, ih]
    change (M * perm n L b (-a)) * (N * perm n L b (-(h : ℤ))) = _
    calc
      _ = M * (perm n L b (-a) * N) * perm n L b (-(h : ℤ)) := by simp only [mul_assoc]
      _ = M * Chess.openPath (halfMap n L b) (h+h) F' *
          perm n L b (-(((p+1 : ℕ) : ℤ)*(h : ℤ))) := by
        rw [hshift, ← ha, perm_add]
        simp only [mul_assoc]
      _ = _ := by
        change Chess.openPath (halfMap n L b) ((h+h)*p) (repeatedBlock n L b h F p) *
          Chess.openPath (halfMap n L b) (h+h) F' * perm n L b (-(((p+1 : ℕ) : ℤ)*(h : ℤ))) = _
        rw [Chess.openPath_mul]
        congr 2
        funext z
        simp only [repeatedBlock, F', Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, a]

/-- Close up a product of the matrix of a path and its adjoint. -/
theorem repeat_openPath (f : (Fin (h+1) → Layer n L b) → ℂ)
    (p : ℕ) (hm : p*h = L.val) :
    let A := Chess.openPath (halfMap n L b) h f
    (A*Aᴴ)^p = Chess.openPath (halfMap n L b) ((h+h)*p)
      (repeatedBlock n L b h (blockMark n L b h f) p) := by
  dsimp only
  rw [openPath_flip, ← mul_assoc, Chess.openPath_mul]
  change (Chess.openPath (halfMap n L b) (h+h) (blockMark n L b h f) *
    perm n L b (-(h : ℤ)))^p = _
  have hm' : (p : ℤ)*(h : ℤ) = L.val := by exact_mod_cast hm
  rw [repeat_block, hm', perm_period, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
