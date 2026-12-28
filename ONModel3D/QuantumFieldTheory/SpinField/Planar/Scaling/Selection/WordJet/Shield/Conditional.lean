module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Wedge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two conditionally independent copies given a finite record. All
averages use the original real measure, with zero versions on null
fibers. Only moments under this measure enter the estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Refine
open scoped Classical

variable {Ω Y : Type} {s : Finset Ω} {q : Ω → ℝ} {b : Ω → Y}

def mass (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x : Ω) : ℝ :=
  ∑ y ∈ s with b y = b x, q y

def kernel (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x y : Ω) : ℝ :=
  if b y = b x then (mass s q b x)⁻¹ * q y else 0

/-- The pair law has no denominator depending on the added records. -/
def twin (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x y : Ω) : ℝ :=
  q x * kernel s q b x y

theorem mass_nonneg (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (x : Ω) :
    0 ≤ mass s q b x := sum_nonneg fun _ hy => hq _ (mem_filter.mp hy).1

theorem kernel_nonneg (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (x : Ω) {y : Ω}
    (hy : y ∈ s) : 0 ≤ kernel s q b x y := by
  unfold kernel
  split
  · exact mul_nonneg (inv_nonneg.mpr (mass_nonneg hq b x)) (hq y hy)
  exact le_rfl

theorem twin_nonneg (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y)
    {x y : Ω} (hx : x ∈ s) (hy : y ∈ s) : 0 ≤ twin s q b x y :=
  mul_nonneg (hq x hx) (kernel_nonneg hq b x hy)

theorem twin_comm (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x y : Ω) :
    twin s q b x y = twin s q b y x := by
  by_cases h : b x = b y
  · simp only [twin, kernel, mass, h, ↓reduceIte]
    ring
  simp only [twin, kernel, h, Ne.symm h, ↓reduceIte, mul_zero]

theorem kernel_sum (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x : Ω) :
    ∑ y ∈ s, kernel s q b x y = (mass s q b x)⁻¹ * mass s q b x := by
  rw [show mass s q b x = ∑ y ∈ s with b y = b x, q y from rfl, mul_sum, sum_filter]
  rfl

theorem kernel_le_one (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (x : Ω) :
    ∑ y ∈ s, kernel s q b x y ≤ 1 := by
  rw [kernel_sum]
  by_cases h : mass s q b x = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

theorem twin_row (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) {x : Ω} (hx : x ∈ s) :
    ∑ y ∈ s, twin s q b x y = q x := by
  simp only [twin, ← mul_sum, kernel_sum]
  by_cases h : mass s q b x = 0
  · have hz := (sum_eq_zero_iff_of_nonneg
      (s := s.filter fun y => b y = b x) (f := q)
      (fun _ hy => hq _ (mem_filter.mp hy).1)).mp h x (mem_filter.mpr ⟨hx, rfl⟩)
    rw [hz, zero_mul]
  rw [inv_mul_cancel₀ h, mul_one]

theorem twin_left (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (F : Ω → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, twin s q b x y * F x = ∑ x ∈ s, q x * F x :=
  sum_congr rfl fun _ hx => by rw [← sum_mul, twin_row hq b hx]

theorem twin_right (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → Y) (F : Ω → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, twin s q b x y * F y = ∑ y ∈ s, q y * F y := by
  rw [sum_comm, ← twin_left hq b F]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [twin_comm]

theorem project_eq (s : Finset Ω) (q : Ω → ℝ) (b : Ω → Y) (f : Ω → Direction) (x : Ω) :
    project s q b f x = ∑ y ∈ s, C (kernel s q b x y) * f y := by
  unfold project mean
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold kernel
  split <;> simp only [map_mul, map_zero, zero_mul, mul_assoc, mass]

theorem project_const {x y : Ω} (h : b x = b y) (s : Finset Ω) (q : Ω → ℝ)
    (f : Ω → Direction) : project s q b f x = project s q b f y := by
  simp only [project, h]

/-- Fourth moments do not increase under projection. -/
theorem project_fourth (hq : ∀ x ∈ s, 0 ≤ q x) (k : ℕ) (b : Ω → Y)
    (f : Ω → Direction) :
    ∑ x ∈ s, q x * testNorm k 1 (project s q b f x)^4 ≤
      ∑ x ∈ s, q x * testNorm k 1 (f x)^4 := by
  rw [← twin_right hq b (fun x => testNorm k 1 (f x)^4)]
  refine sum_le_sum fun x hx => ?_
  simp only [twin, mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hq x hx)
  have hn : ∀ y ∈ s, 0 ≤ kernel s q b x y := fun y hy => kernel_nonneg hq b x hy
  refine le_trans ?_ (fourth hn (kernel_le_one _ _ _ _) (fun y => testNorm k 1 (f y)))
  refine pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
  rw [project_eq]
  refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun y hy => ?_)
  rw [test_scale, abs_of_nonneg (hn y hy)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
