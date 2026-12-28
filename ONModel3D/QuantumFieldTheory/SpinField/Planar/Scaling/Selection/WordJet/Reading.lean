module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating out the mark in a raw joint table. The cost of an
unpredicted mark occurs exactly once, in a linear test against total
variation. The conditional quotient is never evaluated off support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries
open scoped Classical

theorem read_sum {J : Type*} (m : ℕ) (u : Finset J) (f : J → PowerSeries ℝ) :
    read m (∑ j ∈ u, f j) = ∑ j ∈ u, read m (f j) := by
  simp only [read, map_sum]
  exact sum_comm

theorem read_weight (m : ℕ) (a : ℝ) (f : PowerSeries ℝ) :
    read m (C a * f) = a * read m f := by
  simp only [read, coeff_C_mul, mul_sum]

/-- One joint table, with a raw bounded mark in physical units. The
moving side has not yet been divided by the predicted marginal. -/
structure Reading where
  Ω : Type
  atoms : Finset Ω
  p : Ω → ℝ
  q : Ω → PowerSeries ℝ
  mark : Ω → ℝ

namespace Reading

variable (v : Reading)

def variation (m : ℕ) : ℝ := ∑ x ∈ v.atoms, |v.p x - read m (v.q x)|

theorem variation_nonneg (m : ℕ) : 0 ≤ v.variation m := sum_nonneg fun _ _ => abs_nonneg _

def mass : ℝ := ∑ x ∈ v.atoms, v.p x

def density : PowerSeries ℝ := ∑ x ∈ v.atoms, v.q x

def numerator : ℝ := ∑ x ∈ v.atoms, v.mark x * v.p x

def marked : PowerSeries ℝ := ∑ x ∈ v.atoms, C (v.mark x) * v.q x

def Bounded (K : ℝ) : Prop := ∀ x ∈ v.atoms, |v.mark x| ≤ K

theorem mass_error (m : ℕ) : |v.mass - read m v.density| ≤ v.variation m := by
  rw [mass, density, read_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem marked_error {K : ℝ} (h : v.Bounded K) (m : ℕ) :
    |v.numerator - read m v.marked| ≤ K * v.variation m := by
  rw [numerator, marked, read_sum, ← sum_sub_distrib, variation, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [read_weight, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)

end Reading

/-- A single-ring marginal of the original terminal law. -/
def fiber (t : Table) {Y : Type} (π : t.Ω → Y) (y : Y) : ℝ :=
  ∑ x ∈ t.atoms with π x = y, t.q x

theorem fiber_nonneg (t : Table) {Y : Type} (π : t.Ω → Y) (y : Y) :
    0 ≤ fiber t π y :=
  sum_nonneg fun x hx => t.q_nonneg x (mem_filter.mp hx).1

theorem fiber_sum {t : Table} {Y : Type} {π : t.Ω → Y} {u : Finset Y}
    (hπ : ∀ x ∈ t.atoms, π x ∈ u) (f : Y → ℝ) :
    ∑ x ∈ t.atoms, t.q x * f (π x) = ∑ y ∈ u, fiber t π y * f y := by
  rw [← sum_fiberwise_of_maps_to hπ]
  refine sum_congr rfl fun y _ => ?_
  rw [fiber, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- A true marked record and an independent reference pair for one leg.
The link to the forecasts consists solely of exact linear observation
identities before conditioning, on positive original marginal atoms. -/
structure Sensor (t : Table) (i : t.I) where
  Y : Type
  keys : Finset Y
  key : t.Ω → Y
  key_mem : ∀ x ∈ t.atoms, key x ∈ keys
  input : Y → Input
  single : Y → Reading
  pair : Reading
  reads : ∀ x ∈ t.atoms, 0 < t.q x → t.leg x i = (input (key x)).forecast
  marginal : ∀ y ∈ keys, 0 < fiber t key y →
    fiber t key y * (input y).mass = (single y).mass ∧
    C (fiber t key y) * (input y).density = (single y).density
  marked : ∀ y ∈ keys, 0 < fiber t key y →
    fiber t key y * (input y).numerator = (single y).numerator ∧
    C (fiber t key y) * (input y).marked = (single y).marked
  reference : ∀ y ∈ keys, 0 < fiber t key y →
    (input y).reference = pair.numerator ∧ (input y).pair = pair.marked

namespace Sensor

variable {t : Table} {i : t.I} (v : Sensor t i) {K : ℝ}

def Bounded (K : ℝ) : Prop := v.pair.Bounded K ∧ ∀ y ∈ v.keys, (v.single y).Bounded K

def variation (m : ℕ) : ℝ := (∑ y ∈ v.keys, (v.single y).variation m) + v.pair.variation m

theorem variation_nonneg (m : ℕ) : 0 ≤ v.variation m :=
  add_nonneg (sum_nonneg fun _ _ => Reading.variation_nonneg _ _) (Reading.variation_nonneg _ _)

theorem key_error (hK : 0 ≤ K) (h : v.Bounded K) (m : ℕ) (y : v.Y) (hy : y ∈ v.keys) :
    fiber t v.key y * (v.input y).forecast.discrepancy m ≤
      (1+K) * (v.single y).variation m + fiber t v.key y * (K * v.pair.variation m) := by
  rcases (fiber_nonneg t v.key y).eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul, zero_mul, add_zero]
    exact mul_nonneg (by positivity) (Reading.variation_nonneg _ _)
  obtain ⟨hp, hq⟩ := v.marginal y hy h₀
  obtain ⟨hp', hq'⟩ := v.marked y hy h₀
  obtain ⟨hr, hr'⟩ := v.reference y hy h₀
  have he (a b : ℝ) : fiber t v.key y * |a-b| = |fiber t v.key y * a - fiber t v.key y * b| := by
    rw [← mul_sub, abs_mul, abs_of_pos h₀]
  rw [Input.discrepancy_eq, mul_add, mul_add, he _ (read m (v.input y).density),
    he _ (read m (v.input y).marked), hp, hp', ← read_weight, hq,
    ← read_weight, hq', hr, hr', add_right_comm]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (v.pair.marked_error h.1 m) h₀.le)
  rw [add_mul, one_mul]
  exact add_le_add ((v.single y).mass_error m) ((v.single y).marked_error (h.2 y hy) m)

/-- Integrating the conditional cost removes all marginal denominators. -/
theorem integrated (hK : 0 ≤ K) (h : v.Bounded K) (hm : ∑ x ∈ t.atoms, t.q x ≤ 1) (m : ℕ) :
    ∑ x ∈ t.atoms, t.q x * (t.leg x i).discrepancy m ≤ (1+K) * v.variation m := by
  calc
    _ = ∑ x ∈ t.atoms, t.q x * (v.input (v.key x)).forecast.discrepancy m := by
      refine sum_congr rfl fun x hx => ?_
      rcases (t.q_nonneg x hx).eq_or_lt with h₀ | h₀
      · rw [← h₀, zero_mul, zero_mul]
      · rw [v.reads x hx h₀]
    _ = ∑ y ∈ v.keys, fiber t v.key y * (v.input y).forecast.discrepancy m :=
      fiber_sum v.key_mem (fun y => (v.input y).forecast.discrepancy m)
    _ ≤ _ := by
      refine (sum_le_sum (v.key_error hK h m)).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, variation, mul_add]
      refine add_le_add le_rfl ?_
      have hs : ∑ y ∈ v.keys, fiber t v.key y ≤ 1 := by
        simpa using (fiber_sum v.key_mem (fun _ => 1)).symm.trans_le (by simpa using hm)
      exact (mul_le_of_le_one_left (mul_nonneg hK (Reading.variation_nonneg _ _)) hs).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (Reading.variation_nonneg _ _))

end Sensor
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
