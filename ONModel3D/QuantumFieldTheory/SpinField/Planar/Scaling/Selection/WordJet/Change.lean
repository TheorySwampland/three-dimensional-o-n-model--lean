module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two actual bases with a common finite terminal record. All likelihood
ratios live in the density slot and are used only on common good atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open PowerSeries Finset

structure Change where
  Ω : Type
  I : Type
  atoms : Finset Ω
  legs : Finset I
  p : Ω → ℝ
  q : Ω → ℝ
  P : Ω → Direction
  Q : Ω → Shift
  pair : Ω → I → Pair
  hp : ∀ x ∈ atoms, 0 ≤ p x
  hq : ∀ x ∈ atoms, 0 ≤ q x
  p_unit : ∀ x ∈ atoms, coeff 0 (P x) = 1
  q_unit : ∀ x ∈ atoms, coeff 0 (Q x) = 1

namespace Change

variable (t : Change) {k m d : ℕ} {a r δ : ℝ}

def source (x : t.Ω) (i : Option t.I) : Shift :=
  i.elim (t.Q x) fun j => (t.pair x j).f

def target (x : t.Ω) (i : Option t.I) : Direction :=
  i.elim (t.P x) fun j => (t.pair x j).F

def substitute (x : t.Ω) (i : Option t.I) : Direction :=
  i.elim (C (t.p x / t.q x) * t.P x) fun j => (t.pair x j).F

/-- Before translation the total degree is restricted to m. -/
def translated (m k : ℕ) : ℝ :=
  ∑ x ∈ t.atoms, t.q x * coeff k (read m (t.Q x * ∏ i ∈ t.legs, (t.pair x i).f))

def actual (k : ℕ) : ℝ :=
  ∑ x ∈ t.atoms, t.p x * coeff k (t.P x * ∏ i ∈ t.legs, (t.pair x i).F)

theorem substitute_prod (x : t.Ω) (hx : 0 < t.q x) (k : ℕ) (a : ℝ) :
    t.p x * observe k a (∏ i ∈ t.legs.insertNone, t.target x i) =
      t.q x * observe k a (∏ i ∈ t.legs.insertNone, t.substitute x i) := by
  rw [prod_insertNone, prod_insertNone]
  simp only [observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, target, substitute, Option.elim,
    mul_assoc (C _), coeff_C_mul]
  rw [mul_left_comm (a^k) (t.p x / t.q x), ← mul_assoc (t.q x), mul_div_cancel₀ _ hx.ne']

def original (k m : ℕ) (a r : ℝ) (x : t.Ω) : ℝ :=
  1 + 16 * radius (testNorm k a) m (r^2) (t.Q x) +
    ∑ i ∈ t.legs, (t.pair x i).original k m a r

def shifted (k : ℕ) (x : t.Ω) : ℝ :=
  1 + testNorm k 1 (t.P x) + ∑ i ∈ t.legs, (t.pair x i).shifted k

theorem original_one (k m : ℕ) (a r : ℝ) (x : t.Ω) : 1 ≤ t.original k m a r x :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (apply_nonneg _ _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Pair.original_nonneg _ _ _ _ _))

theorem shifted_one (k : ℕ) (x : t.Ω) : 1 ≤ t.shifted k x :=
  (le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Pair.shifted_nonneg _ _))

theorem original_pair (k m : ℕ) (a r : ℝ) (x : t.Ω) {i : t.I} (hi : i ∈ t.legs) :
    (t.pair x i).original k m a r ≤ t.original k m a r x :=
  (single_le_sum (f := fun j => (t.pair x j).original k m a r)
    (fun _ _ => Pair.original_nonneg _ _ _ _ _) hi).trans
    (le_add_of_nonneg_left (add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _))))

theorem shifted_pair (k : ℕ) (x : t.Ω) {i : t.I} (hi : i ∈ t.legs) :
    (t.pair x i).shifted k ≤ t.shifted k x :=
  (single_le_sum (f := fun j => (t.pair x j).shifted k)
    (fun _ _ => Pair.shifted_nonneg _ _) hi).trans
    (le_add_of_nonneg_left (add_nonneg zero_le_one (apply_nonneg _ _)))

theorem joint (k m : ℕ) (a r : ℝ) (x : t.Ω) :
    16 * radius (testNorm k a) m (r^2) (t.Q x) ≤ t.original k m a r x :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => Pair.original_nonneg _ _ _ _ _))

theorem source_size (k m : ℕ) (a r : ℝ) (x : t.Ω) (i : Option t.I)
    (hi : i ∈ t.legs.insertNone) :
    radius (testNorm k a) m (r^2) (t.source x i) ≤ t.original k m a r x := by
  cases i with
  | none => exact (le_mul_of_one_le_left (apply_nonneg _ _) (by norm_num)).trans (t.joint k m a r x)
  | some i =>
    exact ((t.pair x i).source_bound _ _ _ _).trans
      (t.original_pair _ _ _ _ _ (some_mem_insertNone.mp hi))

theorem target_size (k : ℕ) (x : t.Ω) (i : Option t.I) (hi : i ∈ t.legs.insertNone) :
    testNorm k 1 (t.target x i) ≤ t.shifted k x := by
  cases i with
  | none =>
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => Pair.shifted_nonneg _ _))
  | some i =>
    exact ((t.pair x i).target_bound _).trans (t.shifted_pair _ _ (some_mem_insertNone.mp hi))

def error (k m : ℕ) (a : ℝ) (x : t.Ω) : ℝ :=
  testNorm k a (C (t.p x) * t.P x - C (t.q x) * read m (t.Q x)) +
    t.q x * ∑ i ∈ t.legs, (t.pair x i).discrepancy k m a

def variation (k m : ℕ) (a : ℝ) : ℝ := ∑ x ∈ t.atoms, t.error k m a x

def momentQ (k m : ℕ) (a r : ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ t.atoms, t.q x * t.original k m a r x ^ d

def momentP (k d : ℕ) : ℝ := ∑ x ∈ t.atoms, t.p x * t.shifted k x ^ d

theorem error_nonneg (k m : ℕ) (a : ℝ) (x : t.Ω) (hx : x ∈ t.atoms) :
    0 ≤ t.error k m a x :=
  add_nonneg (apply_nonneg _ _) (mul_nonneg (t.hq x hx)
    (sum_nonneg fun _ _ => Pair.discrepancy_nonneg _ _ _ _))

theorem error_zero (k m : ℕ) (a : ℝ) (x : t.Ω) (hx : x ∈ t.atoms) :
    |t.p x - t.q x * coeff 0 (read m (t.Q x))| ≤ t.error k m a x := by
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (t.hq x hx)
    (sum_nonneg fun _ _ => Pair.discrepancy_nonneg _ _ _ _)))
  simpa only [map_sub, coeff_C_mul, t.p_unit x hx, mul_one] using
    test_constant k a (C (t.p x) * t.P x - C (t.q x) * read m (t.Q x))

theorem centered (hr : 1 ≤ r) (k m : ℕ) (a : ℝ) (x : t.Ω) (hx : x ∈ t.atoms) :
    |coeff 0 (read m (t.Q x)) - 1| ≤ t.original k m a r x / r := by
  have h := positive_radius (testNorm k a) hr m (t.Q x)
  rw [t.q_unit x hx, map_one] at h
  have h₁ := (test_constant k a _).trans ((read_le_radius _ m hr _).trans h)
  rw [read_sub, read_one, map_sub, coeff_zero_eq_constantCoeff_apply 1, map_one] at h₁
  exact h₁.trans (div_le_div_of_nonneg_right
    (t.source_size k m a r x none none_mem_insertNone) (zero_le_one.trans hr))

end Change
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
