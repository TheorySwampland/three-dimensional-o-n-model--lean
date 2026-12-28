module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-! Along a limiting dilation orbit, every positive angular deficit
forces a strict gain on a nontrivial time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*}

/-- Normalized dilation fixes the field at every real time. -/
def fixed (K : Set X) (S : ℝ → X → X) : Set X :=
  {P | P ∈ K ∧ ∀ t, S t P = P}

/-- The straight-arm deficit vanishes on the entire orbit. -/
def equality (K : Set X) (S : ℝ → X → X) (δ : X → ℝ) : Set X :=
  {P | P ∈ K ∧ ∀ t, δ (S t P) = 0}

/-- The intrinsic potential increment along each orbit. Openness
of the positivity set in time suffices. This allows finite positive
representatives of infinite readings on null sets. -/
structure Increment (K : Set X) (S : ℝ → X → X) (m δ : X → ℝ) : Prop where
  invariant : ∀ P ∈ K, ∀ t, S t P ∈ K
  nonneg : ∀ P ∈ K, 0 ≤ δ P
  lower : ∀ P ∈ K, ∀ t, 0 < δ (S t P) → ∀ᶠ u in 𝓝 t, 0 < δ (S u P)
  integrable : ∀ P ∈ K, ∀ a b, IntervalIntegrable (fun t => δ (S t P)) volume a b
  increment : ∀ P ∈ K, ∀ t, m (S t P) = m P + Real.pi * ∫ u in (0 : ℝ)..t, δ (S u P)

variable {K : Set X} {S : ℝ → X → X} {m δ : X → ℝ} {P : X}

namespace Increment

theorem change (h : Increment K S m δ) (hP : P ∈ K) (a b : ℝ) :
    m (S b P) = m (S a P) + Real.pi * ∫ u in a..b, δ (S u P) := by
  rw [h.increment P hP b, h.increment P hP a,
    ← intervalIntegral.integral_add_adjacent_intervals (h.integrable P hP 0 a)
      (h.integrable P hP a b), mul_add, add_assoc]

theorem monotone (h : Increment K S m δ) (hP : P ∈ K) :
    Monotone (fun t => m (S t P)) := by
  intro a b hab
  change m (S a P) ≤ m (S b P)
  rw [h.change hP a b]
  exact le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le
    (intervalIntegral.integral_nonneg hab fun t _ => h.nonneg _ (h.invariant P hP t)))

/-- A constant potential on one orbit rules out even a single
strictly positive value of the deficit there. -/
theorem equality_of_constant (h : Increment K S m δ) (hP : P ∈ K) {q : ℝ}
    (hc : ∀ t, m (S t P) = q) : P ∈ equality K S δ := by
  refine ⟨hP, fun t => le_antisymm (le_of_not_gt fun ht => ?_)
    (h.nonneg _ (h.invariant P hP t))⟩
  obtain ⟨a, b, ⟨hat, htb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.lower P hP t ht)
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (h.integrable P hP a b)
    (fun _ hu => hab hu) (hat.trans htb)
  have hlt : m (S a P) < m (S b P) := by
    rw [h.change hP a b]
    exact lt_add_of_pos_right _ (mul_pos Real.pi_pos hpos)
  exact (hc a).not_lt (hlt.trans_eq (hc b))

theorem fixed_subset_equality (h : Increment K S m δ) :
    fixed K S ⊆ equality K S δ :=
  fun P hP => h.equality_of_constant hP.1 (q := m P) fun t => congrArg m (hP.2 t)

theorem value_zero (h : Increment K S m δ) (hP : P ∈ K) : m (S 0 P) = m P := by
  rw [h.increment P hP, intervalIntegral.integral_same, mul_zero, add_zero]

end Increment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
