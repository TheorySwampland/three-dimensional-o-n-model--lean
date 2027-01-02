module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the two removals of terminal rings and the common rounding error
in a single coefficient seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset PowerSeries WordJet Network Real
open Recovery.Letter.Restart.Symmetry (Group3)
open Expense (Same)
open scoped Classical

theorem abs_factor (a : Group3) {s : Diagram.Shape} (x : Diagram.Data s) (w : Multiset (Cut.Atom s)) :
    |factor a x w| = 1 := by
  induction w using Multiset.induction_on with
  | empty => simp [factor]
  | cons u w ih =>
    rw [factor,Multiset.map_cons,Multiset.prod_cons,abs_mul,Flow.Mark.Orbit.abs_sign,one_mul]
    exact ih

theorem reflected {q : ℝ} (hq : |q| = 1) (k : ℕ) (p r : Direction) :
    testNorm k 1 (p - C q * r) = testNorm k 1 (r - C q * p) := by
  have hu : C q * C q = (1:Direction) := by
    rw [← map_mul,← sq,← sq_abs,hq,one_pow,map_one]
  have he : C q * (p - C q * r) = -(r - C q * p) := by
    rw [mul_sub,← mul_assoc,hu,one_mul,neg_sub]
  exact calc
    _ = testNorm k 1 (C q * (p - C q * r)) := by rw [test_scale,hq,one_mul]
    _ = _ := by rw [he,map_neg_eq_map]

theorem same_cost {k : ℕ} {x y z : Direction} (h : Same k x y) :
    testNorm k 1 (z-x) = testNorm k 1 (z-y) := by
  rw [testNorm,radius_eq,radius_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sub (coeff i),map_sub (coeff i),h i (mem_range_succ_iff.mp hi)]

theorem compare {q : ℝ} (hq : |q| = 1) {k : ℕ} {p r u v z : Direction} {η δ : ℝ}
    (hp : testNorm k 1 (p-u) ≤ η) (hr : testNorm k 1 (r-v) ≤ η)
    (hv : testNorm k 1 (v-z) ≤ δ) (hz : Same k z (C q * u)) :
    testNorm k 1 (p - C q * r) ≤ η + δ + η := by
  rw [reflected hq,show r - C q * p =
    (r-v) + (v-C q*u) + -(C q * (p-u)) by ring]
  rw [same_cost hz] at hv
  refine (map_add_le_add _ _ _).trans (add_le_add
    ((map_add_le_add _ _ _).trans (add_le_add hr hv)) ?_)
  rwa [map_neg_eq_map,test_scale,hq,one_mul]

theorem absorb {σ : ℝ} (hσ : 0 < σ) :
    ∃ c > (0:ℝ), ∃ d : ℕ, ∀ j ≥ d,
      exp (-((1:ℕ):ℝ)*j) + exp (-σ*j) + exp (-((1:ℕ):ℝ)*j) ≤ exp (-c*j) := by
  let c := min 1 σ / 2
  have hc : 0 < c := half_pos (lt_min one_pos hσ)
  obtain ⟨d,hd⟩ := Filter.eventually_atTop.mp (Contact.close_room hc 3)
  refine ⟨c,hc,d,fun j hj => ?_⟩
  have h₁ : exp (-((1:ℕ):ℝ)*j) ≤ exp (-(2*c)*j) := by
    rw [Nat.cast_one]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      (by unfold c; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact min_le_left ..))
      (Nat.cast_nonneg _))
  have h₂ : exp (-σ*j) ≤ exp (-(2*c)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      (by unfold c; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact min_le_right ..))
      (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_left (hd j hj) (exp_pos (-c*j)).le
  rw [← mul_assoc,← exp_add,mul_one,show -c*j + -c*j = -(2*c)*j by ring] at he
  linarith only [he,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
