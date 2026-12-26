module

public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Tail
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Window
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green

/-! Sum the windows against a decreasing axial majorant. Partial summation
allows the volume estimate on every cube to replace a shell count in
disorder/slice.md (7). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open Finset Filter
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad mem_box_iff tendsto_box)

/-- A bound on all partial sums persists after weighting by a decreasing
function of the radius. Subtract the value on the last shell and apply
the induction hypothesis on the smaller cube. -/
theorem radial_sum_le {f : Site → ℝ} {b : ℕ → ℝ}
    (hc : ∀ R : ℕ, ∑ x ∈ box R, f x ≤ ∑ i ∈ range (R + 1), b i)
    (R : ℕ) {τ : ℕ → ℝ} (ht : Antitone τ) (h0 : 0 ≤ τ R) :
    ∑ x ∈ box R, f x * τ (rad x) ≤ ∑ i ∈ range (R + 1), b i * τ i := by
  induction R generalizing τ with
  | zero =>
    have he : ∑ x ∈ box 0, f x * τ (rad x) = (∑ x ∈ box 0, f x) * τ 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [Nat.eq_zero_of_le_zero (mem_box_iff.mp hx)]
    rw [he]
    simpa using mul_le_mul_of_nonneg_right (hc 0) h0
  | succ R ih =>
    let σ (i : ℕ) := τ i - τ (R + 1)
    have hi := ih (τ := σ) (fun _ _ h => sub_le_sub (ht h) le_rfl)
      (sub_nonneg.mpr (ht R.le_succ))
    have hf : ∑ x ∈ box R, f x * σ (rad x) = ∑ x ∈ box (R + 1), f x * σ (rad x) := by
      apply sum_subset (fun x hx => mem_box_iff.mpr ((mem_box_iff.mp hx).trans R.le_succ))
      intro x hx hn
      rw [mem_box_iff] at hx hn
      rw [show rad x = R + 1 by omega]
      simp [σ]
    have hb : ∑ i ∈ range (R + 1), b i * σ i =
        ∑ i ∈ range (R + 1 + 1), b i * σ i := by
      rw [sum_range_succ _ (R + 1)]
      simp [σ]
    rw [hf, hb] at hi
    have h := add_le_add hi (mul_le_mul_of_nonneg_right (hc (R + 1)) h0)
    simpa only [σ, mul_sub, sum_sub_distrib, ← sum_mul, sub_add_cancel] using h

variable {G : Site → ℝ} {C s : ℝ} {a b : ℕ}

theorem Input.sum_cube_le (h : Input G C s) (hab : a ≤ b) (R : ℕ) :
    ∑ j ∈ Ico a b, ∑ x ∈ box R, weight (2 ^ j) x * G x ≤ 2376 * C * s := by
  let F (x : Site) := ∑ j ∈ Ico a b, weight (2 ^ j) x
  have hc (r : ℕ) : ∑ x ∈ box r, F x ≤
      ∑ i ∈ range (r + 1), 2376 * (1 + (i : ℝ)) ^ 2 := by
    rw [← mul_sum]
    exact (cube_weight_le hab r).trans ((mul_le_mul_of_nonneg_left (cube_le_sum r)
      (by norm_num : (0 : ℝ) ≤ 792)).trans_eq (by ring))
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ box R, F x * G (axis (rad x)) := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (h.le_axis x)
        (sum_nonneg fun _ _ => weight_nonneg _ _)
    _ ≤ ∑ i ∈ range (R + 1), 2376 * (1 + (i : ℝ)) ^ 2 * G (axis i) :=
      radial_sum_le hc R h.antitone (h.nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.axis_sum R) (by norm_num)

/-- Any finite interval of dyadic scales costs at most a fixed multiple
of the total mass, independently of its endpoints. -/
theorem Input.sum_J_le (h : Input G C s) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, J (2 ^ j) G ≤ 2376 * C * s := by
  have ht := tendsto_finsetSum (Ico a b) fun j _ =>
    (summable_weight h.nonneg h.summable (2 ^ j)).hasSum.comp tendsto_box
  exact le_of_tendsto ht (Eventually.of_forall (h.sum_cube_le hab))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
