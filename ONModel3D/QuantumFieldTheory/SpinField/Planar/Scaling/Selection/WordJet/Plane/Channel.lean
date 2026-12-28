module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two true zero-degree ring experiments and a single polynomial
lift of each source channel give the inputs of a word comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries Real

variable {t : Change} {a K : ℝ} {f : Panel t} {k m d : ℕ}

theorem original_slot (t : Change) (x : t.Ω) (i : Option t.I) (k m : ℕ)
    (a r : ℝ) :
    0 ≤ t.originalSlot k m a r x i ∧
    t.originalSlot k m a r x i ≤ 16 * ∑ j : Fin 3,
      radius (testNorm k a) m (r^2) (original t x i j) := by
  cases i with
  | none =>
    simp only [Change.originalSlot, Option.elim, Fin.sum_univ_three, original, radius_one,
      realNorm_eq, abs_one, map_zero, add_zero]
    exact ⟨add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _)), by linarith⟩
  | some i =>
    exact ⟨Pair.original_nonneg _ _ _ _ _, by simp [Change.originalSlot, Fin.sum_univ_three,
      original, Pair.original]⟩

theorem shifted_slot (t : Change) (x : t.Ω) (i : Option t.I) (k : ℕ) :
    0 ≤ t.shiftedSlot k x i ∧
    t.shiftedSlot k x i ≤ 16 * ∑ j : Fin 3, testNorm k 1 (shifted t x i j) := by
  cases i with
  | none =>
    simp only [Change.shiftedSlot, Option.elim, Fin.sum_univ_three, shifted, test_one, map_zero,
      add_zero]
    have hp := apply_nonneg (testNorm k 1) (t.P x)
    exact ⟨add_nonneg zero_le_one hp, by linarith only [hp]⟩
  | some i =>
    refine ⟨Pair.shifted_nonneg _ _, ?_⟩
    simp only [Change.shiftedSlot, Option.elim, Fin.sum_univ_three, shifted, Pair.shifted,
      map_zero, zero_add]
    linarith only [apply_nonneg (testNorm k 1) (t.pair x i).F]

theorem Fits.original_moment (h : Fits t a f) (ha : 0 < a) (i : Option t.I)
    (he : ∀ j, ∀ r ∈ range (m+1), ∀ l ∈ range (m+1),
      ∑ x ∈ t.atoms, t.q x * |coeff l (sample (r:ℝ) (f x i j))|^d ≤ K) (k : ℕ) :
    ∑ x ∈ t.atoms, t.q x * (t.originalSlot k m a (√a)⁻¹ x i)^d ≤
      16^d * (3^(d+1) * (interpolationCost m k ^ d * ((m+1:ℝ)^(d+1)*((m+1:ℝ)^(d+1)*K)))) := by
  refine panel_moment (Z := fun x j => radius (testNorm k a) m (((√a)⁻¹)^2) (original t x i j))
    t.hq (fun _ _ _ => apply_nonneg _ _) (fun x _ => (original_slot t x i _ _ _ _).1)
    (fun x _ => (original_slot t x i _ _ _ _).2) (fun j => ?_)
  rw [inv_pow, sq_sqrt ha.le]
  refine le_trans ?_ (plane_moment (f := fun x => f x i j) t.hq ha
    (fun x hx => h.graded x hx i j) (he j) k)
  exact sum_le_sum fun x hx => by rw [h.scaled x hx]

theorem shifted_moment (t : Change) (i : Option t.I)
    (he : ∀ j, ∀ l ∈ range (k+1),
      ∑ x ∈ t.atoms, t.p x * |coeff l (shifted t x i j)|^d ≤ K) :
    ∑ x ∈ t.atoms, t.p x * (t.shiftedSlot k x i)^d ≤
      16^d * (3^(d+1) * ((k+1:ℝ)^(d+1)*K)) :=
  panel_moment (Z := fun x j => testNorm k 1 (shifted t x i j))
    t.hp (fun _ _ _ => apply_nonneg _ _) (fun x _ => (shifted_slot t x i _).1)
    (fun x _ => (shifted_slot t x i _).2)
    (fun j => scalar_moment (f := fun x => shifted t x i j) t.hp (he j))

theorem Graded.pack_constant {g : Form} (hg : Graded g) (a : ℝ) :
    coeff 0 (pack a g) = C (coeff 0 (coeff 0 (pack a g))) := by
  ext j
  rw [coeff_pack, coeff_C, coeff_pack]
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((hg 0).trans_lt (Nat.zero_lt_succ j))]
    simp

theorem Fits.second {z w U V c : ℝ} {J : ℕ} (h : Fits t a f) (hu : 1 ≤ U)
    (hp : Meet.Marker.Restored t.origin z J U V c)
    (hq : Meet.Marker.Restored t.origin.actual w J U V c) (k : ℕ) :
    t.Second k a (2*U) := by
  refine Change.second_of_zero (by linarith only [hu]) ?_ ?_ ?_ k a
  · intro x hx i
    change coeff 0 (original t x (some i) 2) = C (coeff 0 (coeff 0 (original t x (some i) 2)))
    rw [h.scaled x hx]
    exact (h.graded x hx _ _).pack_constant _
  · simpa only [Change.origin, Pair.origin, coeff_map, coeff_zero_eq_constantCoeff_apply] using
      Table.actual_subword hq
  · simpa only [Change.origin, Pair.origin, coeff_zero_eq_constantCoeff_apply] using
      hp.subword.absolute

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
