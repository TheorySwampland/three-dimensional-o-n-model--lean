module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Repeat
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Repeating a block of angled transfer steps -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (perm rot rot_add perm_add perm_period perm_zero repeatedBlock blockMark flip repeatMark)
open StatisticalMechanics.Cylinder Matrix

section
variable (β : Length.Band) (n : ℕ) (L b : ℕ+)

theorem halfMap_ne_zero (x y : Layer n L b) : halfMap β n L b x y ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hw (a : Angular.Bits n) : 0 < w n a :=
    Real.sqrt_pos.2 (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have he (a c : Angular.Bits n) : 0 < edge β n a c := Real.exp_pos _
  have hv (v : Layer n L b) : 0 < Skew.vertical (w n) (edge β n) v :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => mul_pos (hw _) (he _ _)
  have ha : 0 < Skew.across (edge β n) x y :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => mul_pos (he _ _) (he _ _)
  exact (mul_pos (mul_pos (hv x) (hv y)) (pow_pos ha 2)).ne'

variable (h : ℕ)

/-- Each copy of a block leaves one rotation at its right endpoint.
Moving those rotations past the later copies produces the rotated block observables. -/
theorem repeat_block (F : (Fin (h+h+1) → Layer n L b) → ℂ) (p : ℕ) :
    (Chess.openPath (halfMap β n L b) (h+h) F * perm n L b (-(h : ℤ))) ^ p =
      Chess.openPath (halfMap β n L b) ((h+h)*p) (repeatedBlock n L b h F p) *
        perm n L b (-((p : ℤ)*(h : ℤ))) := by
  induction p with
  | zero =>
    have hf : repeatedBlock n L b h F 0 = fun _ => 1 := by
      funext z
      simp [repeatedBlock]
    simp [hf, Chess.openPath_blank (halfMap β n L b) 0 (halfMap_ne_zero β n L b)]
  | succ p ih =>
    let M := Chess.openPath (halfMap β n L b) ((h+h)*p) (repeatedBlock n L b h F p)
    let N := Chess.openPath (halfMap β n L b) (h+h) F
    let a : ℤ := (p : ℤ)*(h : ℤ)
    let F' (z : Fin (h+h+1) → Layer n L b) := F (fun j => rot n L b a (z j))
    have hshift : perm n L b (-a) * N =
        Chess.openPath (halfMap β n L b) (h+h) F' * perm n L b (-a) := by
      simpa only [N, F', neg_neg] using perm_openPath β n L b (-a) (h+h) F
    have ha : -a + -(h : ℤ) = -(((p+1 : ℕ) : ℤ)*(h : ℤ)) := by
      rw [Nat.cast_succ]
      dsimp only [a]
      ring
    rw [pow_succ, ih]
    change (M * perm n L b (-a)) * (N * perm n L b (-(h : ℤ))) = _
    calc
      _ = M * (perm n L b (-a) * N) * perm n L b (-(h : ℤ)) := by simp only [mul_assoc]
      _ = M * Chess.openPath (halfMap β n L b) (h+h) F' *
          perm n L b (-(((p+1 : ℕ) : ℤ)*(h : ℤ))) := by
        rw [hshift, ← ha, perm_add]
        simp only [mul_assoc]
      _ = _ := by
        change Chess.openPath (halfMap β n L b) ((h+h)*p) (repeatedBlock n L b h F p) *
          Chess.openPath (halfMap β n L b) (h+h) F' * perm n L b (-(((p+1 : ℕ) : ℤ)*(h : ℤ))) = _
        rw [Chess.openPath_mul]
        congr 2
        funext z
        simp only [repeatedBlock, F', Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, a]

/-- Close up a product of the matrix of a path and its adjoint. -/
theorem repeat_openPath (f : (Fin (h+1) → Layer n L b) → ℂ)
    (p : ℕ) (hm : p*h = L.val) :
    let A := Chess.openPath (halfMap β n L b) h f
    (A*Aᴴ)^p = Chess.openPath (halfMap β n L b) ((h+h)*p)
      (repeatedBlock n L b h (blockMark n L b h f) p) := by
  dsimp only
  rw [openPath_flip, ← mul_assoc, Chess.openPath_mul]
  change (Chess.openPath (halfMap β n L b) (h+h) (blockMark n L b h f) *
    perm n L b (-(h : ℤ)))^p = _
  have hm' : (p : ℤ)*(h : ℤ) = L.val := by exact_mod_cast hm
  rw [repeat_block, hm', perm_period, mul_one]

end

/-- The trace of the repeated Gram operator is the cycle sum with the
rotated forward and reflected path observables. -/
theorem repeat_trace (β : Length.Band) (n : ℕ) (L b : ℕ+) (h p : ℕ) (_hp : 0 < p) (_hh : 0 < h)
    (hm : p*h = L.val) (f : (Fin (h+1) → Layer n L b) → ℂ) :
    let A := Chess.openPath (halfMap β n L b) h f
    ((A*Aᴴ)^p).trace = ∑ x : ZMod (2*L.val) → Layer n L b,
      (∏ j, halfMap β n L b (x j) (x (j+1))) * repeatMark n L b h p f x := by
  dsimp only
  rw [repeat_openPath β n L b h f p hm]
  have hlen : (h+h)*p = 2*L.val := by rw [← hm]; ring
  let F := repeatedBlock n L b h (blockMark n L b h f) p
  let G (z : Fin (2*L.val+1) → Layer n L b) :=
    F (fun d => z (d.cast (congrArg (·+1) hlen)))
  have hcast := Chess.openPath_cast (halfMap β n L b) hlen G
  have hf : (fun z => G (fun d => z (d.cast (congrArg (·+1) hlen.symm)))) = F := by
    rfl
  rw [hf] at hcast
  change (Chess.openPath (halfMap β n L b) ((h+h)*p) F).trace = _
  rw [hcast, Chess.trace_openPath]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  simp only [G, F, repeatedBlock, repeatMark]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hn (u : Fin (h+1)) : (h+h)*i.val+u.val = 2*i.val*h+u.val := by ring
  have hr (u : Fin (h+1)) : (h+h)*i.val+(h+u.rev.val) = 2*(i.val+1)*h-u.val := by
    rw [Fin.val_rev, show 2*(i.val+1)*h = (h+h)*i.val+(h+h) by ring]
    omega
  have ha (u : Fin (h+1)) : ((h : ℤ)-(u.val : ℤ)) + (i.val : ℤ)*(h : ℤ) =
      ((i.val : ℤ)+1)*(h : ℤ)-(u.val : ℤ) := by ring
  simp only [blockMark, Light.Slab.Tilt.flip, Fin.val_cast, rot_add, hn, hr, ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
