module

public import NonzeroQFT.HankelSpectrumMeasure
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The signed Hausdorff condition in finite differences.
Branching into a shift and a first difference gives the total
variation at each finite refinement. Its increasing limit produces
the positive and negative moment sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hankelDiff)
open scoped Topology

def step (s : ℕ → ℝ) (j k : ℕ) : ℝ := (hankelDiff^[k]) s j

def variation (s : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,j,k => |step s j k|
  | n+1,j,k => variation s n (j+1) k + variation s n j (k+1)

def Bounded (s : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ n, variation s n 0 0 ≤ D

/-- The second condition excludes an atom at the zero endpoint. -/
def Regular (s : ℕ → ℝ) (D : ℝ) : Prop :=
  Bounded s D ∧ Tendsto (step s 0) atTop (𝓝 0)

variable {s : ℕ → ℝ} {D : ℝ}

theorem next (s : ℕ → ℝ) (j k : ℕ) : step s j (k+1) = step s j k - step s (j+1) k := by
  rw [step,Function.iterate_succ_apply']
  rfl

theorem nonneg (s : ℕ → ℝ) (n j k : ℕ) : 0 ≤ variation s n j k := by
  induction n generalizing j k with
  | zero => exact abs_nonneg _
  | succ n ih => exact add_nonneg (ih _ _) (ih _ _)

theorem monotone (s : ℕ → ℝ) (j k : ℕ) : Monotone (fun n => variation s n j k) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing j k with
  | zero =>
    change |step s j k| ≤ |step s (j+1) k| + |step s j (k+1)|
    have he : step s (j+1) k + step s j (k+1) = step s j k := by rw [next]; ring
    exact (congrArg abs he.symm).trans_le (abs_add_le _ _)
  | succ n ih => exact add_le_add (ih _ _) (ih _ _)

theorem Bounded.all (h : Bounded s D) (j k n : ℕ) : variation s n j k ≤ D := by
  induction k generalizing n with
  | zero =>
    induction j generalizing n with
    | zero => exact h n
    | succ j ih =>
      exact (le_add_of_nonneg_right (nonneg s n j 1)).trans (ih (n+1))
  | succ k ih =>
    exact (le_add_of_nonneg_left (nonneg s n (j+1) k)).trans (ih (n+1))

def total (s : ℕ → ℝ) (j k : ℕ) := ⨆ n, variation s n j k

theorem Bounded.limit (h : Bounded s D) (j k : ℕ) :
    Tendsto (fun n => variation s n j k) atTop (𝓝 (total s j k)) :=
  tendsto_atTop_ciSup (monotone s j k) ⟨D,Set.forall_mem_range.mpr (h.all j k)⟩

theorem Bounded.next (h : Bounded s D) (j k : ℕ) :
    total s j (k+1) = total s j k - total s (j+1) k := by
  have ht := (h.limit j k).comp (tendsto_add_atTop_nat 1)
  exact eq_sub_iff_add_eq'.mpr (tendsto_nhds_unique
    ((h.limit (j+1) k).add (h.limit j (k+1))) ht)

theorem Bounded.bounds (h : Bounded s D) (j k : ℕ) :
    |step s j k| ≤ total s j k ∧ total s j k ≤ D :=
  ⟨ge_of_tendsto' (h.limit j k) fun n => monotone s j k (Nat.zero_le n),
    le_of_tendsto' (h.limit j k) (h.all j k)⟩

def part (s : ℕ → ℝ) (r : ℝ) (j : ℕ) := (total s j 0 + r * s j) / 2

theorem Bounded.part_step (h : Bounded s D) (r : ℝ) (j k : ℕ) :
    step (part s r) j k = (total s j k + r * step s j k) / 2 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Moment.next, ih, ih, h.next, Moment.next]
    ring

theorem Bounded.complete (h : Bounded s D) (r : ℝ) (hr : |r| ≤ 1) :
    ∀ k j, 0 ≤ (hankelDiff^[k]) (part s r) j := by
  intro k j
  change 0 ≤ step (part s r) j k
  rw [h.part_step]
  have hm := (mul_le_of_le_one_left (abs_nonneg (step s j k)) hr).trans (h.bounds j k).1
  rw [← abs_mul] at hm
  exact div_nonneg (by linarith only [(abs_le.mp hm).1]) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
