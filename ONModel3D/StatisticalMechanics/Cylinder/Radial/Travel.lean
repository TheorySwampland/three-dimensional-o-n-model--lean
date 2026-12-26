module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Frame
import Mathlib.Tactic

/-! Distances between translates from bounds for the three positive steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step step_zero step_one step_two)
open Cylinder.Periodic (T)

namespace Weight

variable {n : ℕ} [NeZero n] {L : ℕ+} {r : ℝ} {f : T n L → ℝ}

def Step (f : T n L → ℝ) (r : ℝ) :=
  ∀ x j, |f (x + step (prismMap n L.val) j) - f x| ≤ r

omit [NeZero n] in
theorem Step.iterate (h : Step f r) (x : T n L) (j : Fin 3) (k : ℕ) :
    |f (x + k • step (prismMap n L.val) j) - f x| ≤ k * r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans ((add_le_add (h _ _) ih).trans_eq (add_comm _ _))

omit [NeZero n] in
theorem Step.triple (h : Step f r) (hr : 0 ≤ r)
    {x y z k : ℕ} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) :
    |f (x,y,z) - f 0| ≤ 3 * k * r := by
  let v := step (prismMap n L.val)
  have he : ((x,y,z) : T n L) = 0 + x • v 0 + y • v 1 + z • v 2 := by
    unfold v
    rw [step_zero, step_one, step_two]
    ext <;> simp [nsmul_eq_mul]
  have h1 {a : ℕ} (ha : a ≤ k) (i : Fin 3) (u : T n L) :
      |f (u + a • v i) - f u| ≤ k * r :=
    (h.iterate u i a).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hr)
  rw [he]
  refine (abs_sub_le _ _ _).trans ((add_le_add (h1 hz 2 _) ((abs_sub_le _ _ _).trans
    (add_le_add (h1 hy 1 _) (h1 hx 0 0)))).trans_eq ?_)
  ring

theorem Step.all (h : Step f r) (hr : 0 ≤ r) (hn : L.val ≤ n) (x : T n L) :
    |f x - f 0| ≤ 3 * n * r := by
  have hc := h.triple hr (ZMod.val_lt x.1).le ((ZMod.val_lt x.2.1).le.trans hn)
    ((ZMod.val_lt x.2.2).le.trans hn)
  simpa using hc

omit [NeZero n] in
theorem Step.corner (h : Step f r) (hr : 0 ≤ r)
    (k : ℕ) (a : Site) (ha : a ∈ Typical.cube 2) :
    |f (prismMap n L.val (k • a)) - f 0| ≤ 3 * k * r := by
  have hn (j : Fin 3) : (k • a) j = (((k • a) j).toNat : ℤ) ∧ ((k • a) j).toNat ≤ k := by
    rw [Pi.smul_apply, nsmul_eq_mul]
    rcases Typical.corner ha j with hj | hj <;> simp [hj]
  let z (j : Fin 3) := ((k • a) j).toNat
  have he : prismMap n L.val (k • a) = ((z 0,z 1,z 2) : T n L) := by
    change (((k • a) 0 : ZMod n), ((k • a) 1 : ZMod L.val), ((k • a) 2 : ZMod L.val)) = _
    rw [(hn 0).1, (hn 1).1, (hn 2).1, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  rw [he]
  exact h.triple hr (hn 0).2 (hn 1).2 (hn 2).2

end Weight


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
