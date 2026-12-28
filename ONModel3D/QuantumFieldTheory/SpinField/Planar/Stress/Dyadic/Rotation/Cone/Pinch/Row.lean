module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Pinch.Axis

/-! # Summing the complete row of possible partners of a magnetic leg -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Finset
variable {ν : Scaling.Collision.State} {s : ℕ}

def rowSum (ν : Scaling.Collision.State) (s n : ℕ) : ℝ :=
  ∑ j ∈ range n, axial ν ((j+1)*s)

theorem rowSum_mono (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    Monotone (rowSum ν s) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => axial_nonneg hν _)

private theorem odd (ν : Scaling.Collision.State) (s n : ℕ) :
    rowSum ν s (2*n+1) = axial ν s + ∑ j ∈ range n,
      (axial ν (2*((j+1)*s)) + axial ν ((2*(j+1)+1)*s)) := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih =>
    unfold rowSum at ih ⊢
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, show 2*n+1+1 = 2*(n+1) by omega, mul_assoc 2]
    ring

private theorem pair_le (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    {c : ℝ} (hc : 0 < c) {T : ℕ}
    (hT : ∀ n ≥ T, axial ν (2*n) ≤ c * axial ν n) (j : ℕ) :
    axial ν (2*((j+1)*s)) + axial ν ((2*(j+1)+1)*s) ≤
      2*c*axial ν ((j+1)*s) + (if j < T then 2*axial ν s else 0) := by
  have hv := axial_antitone hν (show 2*((j+1)*s) ≤ (2*(j+1)+1)*s by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  split
  · have hl : s ≤ 2*((j+1)*s) := by nlinarith
    have hn := mul_nonneg hc.le (axial_nonneg hν ((j+1)*s))
    linarith only [hv, axial_antitone hν hl, hn]
  · rename_i hj
    have hl : T ≤ (j+1)*s := by nlinarith
    linarith only [hv, hT _ hl]

private theorem odd_le (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    {c : ℝ} (hc : 0 < c) {T : ℕ}
    (hT : ∀ n ≥ T, axial ν (2*n) ≤ c * axial ν n) (n : ℕ) :
    rowSum ν s (2*n+1) ≤ (1+2*(T:ℝ))*axial ν s + (2*c)*rowSum ν s n := by
  rw [odd]
  refine (add_le_add le_rfl (sum_le_sum (fun j _ => pair_le hν hs hc hT j))).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter]
  have hh : (range n).filter (· < T) ⊆ range T := fun j hj =>
    mem_range.mpr (mem_filter.mp hj).2
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun _ => 2*axial ν s) hh
    (fun _ _ _ => mul_nonneg zero_le_two (axial_nonneg hν _))
  refine (add_le_add le_rfl (add_le_add le_rfl ht)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, rowSum]
  ring

/-- Each possible partner contributes a nonnegative term, and the full
sum costs only a constant times the magnetic variance at spacing `s`. -/
def Rows (ν : Scaling.Collision.State) (C : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ n, rowSum ν s n ≤ C * boxDensity ν s

theorem Drops.rows (h : Drops ν) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ Rows ν C := by
  obtain ⟨c,hc,hc',T,hT⟩ := h
  have hp : 0 < 1-2*c := by linarith
  let A := (1+2*(T:ℝ))/(1-2*c)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A*pointDecayConstant, mul_pos hA pointDecayConstant_pos, fun s hs n => ?_⟩
  have hb (m : ℕ) : rowSum ν s m ≤ A * axial ν s := by
    induction m with
    | zero =>
      rw [rowSum, range_zero, sum_empty]
      exact mul_nonneg hA.le (axial_nonneg hν _)
    | succ m ih =>
      refine (rowSum_mono hν s (by omega : m+1 ≤ 2*m+1)).trans
        ((odd_le hν hs hc hT m).trans ?_)
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (by positivity :
        0 ≤ 2*c))).trans_eq ?_
      unfold A
      field_simp
      ring
  refine (hb n).trans ?_
  rw [mul_assoc, boxDensity, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (axial_upper hν hs) hA.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
