module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Fourier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Definition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The discrete angular envelope

Pool the two signs of each frequency. Insert a positive lower bound
for the amplitude which has no effect on the positive logarithmic
envelope throughout the allowed height range. Thus every intercept
is an ordinary real logarithm even for absent frequencies.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp log)

abbrev Family := Set (ℤ → ℂ)

def frequencies (N : ℝ) : Finset ℤ := Finset.Icc 0 ⌊N^2⌋

theorem origin (N : ℝ) : 0 ∈ frequencies N :=
  Finset.mem_Icc.mpr ⟨le_rfl, Int.floor_nonneg.mpr (sq_nonneg _)⟩

def pool (N : ℝ) (U : Family) (k : ℤ) : Set ℝ :=
  insert (exp (-(4 * (k : ℝ) * N^16))) {x | ∃ a ∈ U, ∃ j ∈ band N, |j| = k ∧ x = ‖a j‖}

def intercept (N : ℝ) (U : Family) (k : ℤ) := log (sSup (pool N U k))

def level (N : ℝ) (U : Family) (b : ℝ) : ℝ :=
  (frequencies N).sup' ⟨0, origin N⟩ (fun k => 4 * (k : ℝ) * b + intercept N U k)

theorem discrete (N : ℝ) (U : ℕ → Family) : DiscreteSlope (fun j => level N (U j)) N :=
  fun j _ => ⟨frequencies N, intercept N (U j), ⟨0, origin _⟩, fun _ _ => rfl⟩

variable {N b L : ℝ} {a : ℤ → ℂ} {k : ℤ} {U : Family}

def Bounded (N : ℝ) (U : Family) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ U, CoeffBound N 0 L a

private theorem pool_bound (hk : k ∈ frequencies N) (hb : b ∈ Icc 0 (N^16)) (hl : 0 ≤ L)
    (ha : ∀ a ∈ U, CoeffBound N b L a) :
    ∀ x ∈ pool N U k, x ≤ exp (L - 4 * (k : ℝ) * b) := by
  rintro x (rfl | ⟨a, hu, j, hj, rfl, rfl⟩)
  · have hp : 0 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    apply Real.exp_le_exp.mpr
    linarith only [hl, mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 4 * (k : ℝ))]
  rw [Int.cast_abs, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact ha a hu _ hj

theorem Bounded.upper (h : Bounded N U) (hk : k ∈ frequencies N) :
    BddAbove (pool N U k) := by
  obtain ⟨L, hl, ha⟩ := h
  exact ⟨_, pool_bound hk ⟨le_rfl, by positivity⟩ hl ha⟩

theorem Bounded.positive (h : Bounded N U) (hk : k ∈ frequencies N) :
    0 < sSup (pool N U k) :=
  (Real.exp_pos _).trans_le (le_csSup (h.upper hk) (mem_insert _ _))

theorem Bounded.nonneg (h : Bounded N U) (b : ℝ) : 0 ≤ level N U b := by
  have he := Finset.le_sup' (s := frequencies N)
    (fun k => 4 * (k : ℝ) * b + intercept N U k) (origin N)
  refine le_trans ?_ he
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, intercept]
  apply Real.log_nonneg
  have hp := le_csSup (h.upper (origin N)) (mem_insert _ _)
  simpa only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero] using hp

theorem Bounded.coeff (h : Bounded N U) (ha : a ∈ U) (b : ℝ) :
    CoeffBound N b (level N U b) a := by
  intro k hk
  have hk' : |k| ∈ frequencies N :=
    Finset.mem_Icc.mpr ⟨abs_nonneg _, abs_le.mpr (Finset.mem_Icc.mp hk)⟩
  have he := Finset.le_sup' (s := frequencies N)
    (fun j => 4 * (j : ℝ) * b + intercept N U j) hk'
  have hp : ‖a k‖ ≤ sSup (pool N U |k|) :=
    le_csSup (h.upper hk') (.inr ⟨a, ha, k, hk, rfl, rfl⟩)
  refine le_trans ?_ (Real.exp_le_exp.mpr he)
  rw [Real.exp_add, intercept, Real.exp_log (h.positive hk'), Int.cast_abs, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

theorem level_le (hb : b ∈ Icc 0 (N^16)) (hl : 0 ≤ L) (h : ∀ a ∈ U, CoeffBound N b L a) :
    level N U b ≤ L := by
  unfold level
  refine Finset.sup'_le _ _ fun k hk => ?_
  have he := pool_bound hk hb hl h
  have hp : 0 < sSup (pool N U k) := (Real.exp_pos _).trans_le
    (le_csSup (show BddAbove (pool N U k) from ⟨_, he⟩) (mem_insert _ _))
  have hn : (pool N U k).Nonempty := ⟨_, mem_insert _ _⟩
  rw [intercept, add_comm, ← le_sub_iff_add_le, Real.log_le_iff_le_exp hp]
  exact csSup_le hn he

theorem level_empty {N b : ℝ} (hb : b ∈ Icc 0 (N^16)) : level N ∅ b = 0 :=
  le_antisymm (level_le hb le_rfl fun _ h => h.elim)
    (Bounded.nonneg (U := ∅) ⟨0, le_rfl, fun _ h => h.elim⟩ b)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
