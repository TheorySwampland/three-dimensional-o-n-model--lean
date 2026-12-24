module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Post
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A deterministic path between two sites. The bonds at consecutive sites are near
each other, so the difference between a bond representative at one end and the
site representative at the other end is at most the sum of the jumps along the
path, continuity/variable.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Compact (dist_eq_natCast)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Move every coordinate from zero towards z by at most j. -/
def creep (z : Site) (j : ℕ) : Site := fun i => max (-(j:ℤ)) (min j (z i))

/-- The least radius of a box around zero which contains z. -/
def size (z : Site) : ℕ := ⌈‖z‖⌉₊

theorem abs_le_size (z : Site) (i : Fin 3) : |z i| ≤ size z := by
  have h : ((|z i| : ℤ) : ℝ) ≤ size z := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Int.cast_abs, ← Real.norm_eq_abs, Int.norm_cast_real]
    exact norm_le_pi_norm z i
  exact_mod_cast h

theorem size_le (z : Site) : (size z : ℝ) ≤ ‖z‖ := by
  obtain ⟨l, hl⟩ := dist_eq_natCast z 0
  rw [dist_zero_right] at hl
  rw [size, hl, Nat.ceil_natCast]

theorem creep_zero (z : Site) : creep z 0 = 0 := by
  funext i
  simp only [creep, Nat.cast_zero, neg_zero, Pi.zero_apply]
  omega

theorem creep_size (z : Site) : creep z (size z) = z := by
  funext i
  have := abs_le.mp (abs_le_size z i)
  simp only [creep]
  omega

theorem creep_near (x z : Site) (j : ℕ) :
    ((x + creep z j, 0) : LatticeBond) ∈ Span.near (x + creep z j) ∧
      ((x + creep z (j + 1), 0) : LatticeBond) ∈ Span.near (x + creep z j) := by
  have h1 (k : Fin 3) : |creep z (j + 1) k - creep z j k| ≤ 1 := by
    simp only [creep, abs_le]
    push_cast
    omega
  have h2 (k : Fin 3) : (Pi.single 0 1 : Site) k = 0 ∨ (Pi.single 0 1 : Site) k = 1 := by
    by_cases h : k = 0
    · subst h
      simp
    · simp [h]
  refine ⟨Span.mem_near_iff.mpr ⟨fun k => ?_, fun k => ?_⟩, Span.mem_near_iff.mpr
    ⟨fun k => ?_, fun k => ?_⟩⟩
  · simp
  · simp only [target, Pi.add_apply]
    rcases h2 k with h | h <;> rw [h] <;> simp
  · have := abs_le.mp (h1 k)
    simp only [Pi.add_apply, abs_le]
    omega
  · have := abs_le.mp (h1 k)
    simp only [target, Pi.add_apply, abs_le]
    rcases h2 k with h | h <;> rw [h] <;> omega

/-- The jumps along the path from x to x + z. -/
def toil (H : Site → ℝ≥0∞) (x z : Site) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (size z + 1), H (x + creep z j)

theorem along_le {v : LatticeBond → ℝ} {H : Site → ℝ≥0∞}
    (h : ∀ i, ∀ e ∈ Span.near i, ∀ f ∈ Span.near i, ‖v e - v f‖ₑ ≤ H i) (x z : Site) (k : ℕ) :
    ‖v (x, 0) - v (x + creep z k, 0)‖ₑ ≤ ∑ j ∈ Finset.range k, H (x + creep z j) := by
  induction k with
  | zero => simp [creep_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := creep_near x z k
    calc _ = ‖(v (x, 0) - v (x + creep z k, 0)) +
          (v (x + creep z k, 0) - v (x + creep z (k + 1), 0))‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add ih (h _ _ h1.1 _ h1.2))

/-- From a bond near x to a site x + z. -/
theorem reach_le {v : LatticeBond → ℝ} {H : Site → ℝ≥0∞} {w : ℝ} {x z : Site}
    (h : ∀ i, ∀ e ∈ Span.near i, ∀ f ∈ Span.near i, ‖v e - v f‖ₑ ≤ H i)
    (hw : ∀ e ∈ Span.near (x + z), ‖v e - w‖ₑ ≤ H (x + z)) {b : LatticeBond}
    (hb : b ∈ Span.near x) : ‖v b - w‖ₑ ≤ 2 * toil H x z := by
  have h0 := (creep_near x z 0).1
  rw [creep_zero, add_zero] at h0
  have h1 := (creep_near x z (size z)).1
  rw [creep_size] at h1
  have h2 := along_le h x z (size z)
  rw [creep_size] at h2
  have h3 : H x ≤ toil H x z := by
    have := Finset.single_le_sum (f := fun j => H (x + creep z j)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.succ_pos (size z)))
    rwa [creep_zero, add_zero] at this
  have h4 : ∑ j ∈ Finset.range (size z), H (x + creep z j) + H (x + z) = toil H x z := by
    rw [toil, Finset.sum_range_succ, creep_size]
  calc ‖v b - w‖ₑ = ‖(v b - v (x, 0)) + ((v (x, 0) - v (x + z, 0)) + (v (x + z, 0) - w))‖ₑ := by
        congr 1
        ring
    _ ≤ H x + (∑ j ∈ Finset.range (size z), H (x + creep z j) + H (x + z)) :=
        (eNorm_add_le _ _).trans (add_le_add (h _ _ hb _ h0)
          ((eNorm_add_le _ _).trans (add_le_add h2 (hw _ h1))))
    _ ≤ _ := by
        rw [h4, two_mul]
        exact add_le_add h3 le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
