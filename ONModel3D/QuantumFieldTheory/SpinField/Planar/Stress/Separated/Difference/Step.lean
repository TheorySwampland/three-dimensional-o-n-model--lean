module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Sequence

/-!
# Coordinate secants on the lattice

A bound on the second forward difference controls the distance between
the first difference and any secant in the same direction. The integer
step count is rounded down so the whole segment stays in the chart.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter QFTInfra.Foundation
open scoped Topology

namespace Difference

private theorem telescope {F : ℕ → ℝ} {m : ℕ} {b : ℝ}
    (h : ∀ j < m, |F (j + 1) - F j| ≤ b) : |F m - F 0| ≤ (m : ℝ) * b := by
  have ht := dist_le_range_sum_of_dist_le (f := F) m (d := fun _ => b)
    (fun {j} hj => by rw [dist_comm, Real.dist_eq]; exact h j hj)
  rw [dist_comm, Real.dist_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  exact ht

private theorem secant_bound {F G : ℕ → ℝ} {a C : ℝ} {m : ℕ} (ha : 0 < a)
    (hC : 0 ≤ C) (hm : 0 < (m : ℝ) * a)
    (hF : ∀ j, F (j + 1) - F j = a * G j)
    (hG : ∀ j < m, |G (j + 1) - G j| ≤ a * C) :
    |(F m - F 0) / ((m : ℝ) * a) - G 0| ≤ (m : ℝ) * a * C := by
  let H := fun i : ℕ => F i - i * a * G 0
  have hH : ∀ j < m, |H (j + 1) - H j| ≤ a * (m * a * C) := by
    intro j hj
    have hG' : |G j - G 0| ≤ m * a * C := by
      rw [mul_assoc]
      exact (telescope (F := G) (fun i hi => hG i (hi.trans hj))).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (mul_nonneg ha.le hC))
    rw [show H (j + 1) - H j = a * (G j - G 0) by
      simp only [H, Nat.cast_add, Nat.cast_one]
      linarith only [hF j], abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hG' ha.le
  have h := telescope hH
  simp only [H, Nat.cast_zero, zero_mul, sub_zero] at h
  rw [div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm (_ * C),
    mul_assoc (m : ℝ) a (_ * C), sub_right_comm]
  exact h

variable {n : ℕ}

/-- The lattice unit step in one coordinate of one insertion. -/
def step (p : Fin n × Fin 3) : Fin n → Site := Pi.single p.1 (Pi.single p.2 1)

/-- The matching vector in physical configuration space. -/
def tangent (p : Fin n × Fin 3) : Config 2 n := Pi.single p.1 (Pi.single p.2 1)

theorem tangent_norm (p : Fin n × Fin 3) : ‖tangent p‖ = 1 := by
  simp only [tangent, Pi.norm_single, norm_one]

theorem position_shift (a : Spacing) (x : Fin n → Site) (p : Fin n × Fin 3) (j : ℕ) :
    position a ∘ (x + j • step p) = position a ∘ x + ((j : ℝ) * a.val) • tangent p := by
  funext i d
  by_cases hi : i = p.1 <;> by_cases hd : d = p.2 <;>
    simp [step, tangent, position, hi, hd]
  ring

/-- Error of the coordinate secant over `m` lattice steps. -/
theorem difference_secant (a : Spacing) (F : (Fin n → Site) → ℝ) (x : Fin n → Site)
    (p : Fin n × Fin 3) (I : List (Fin n × Fin 3)) {m : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hm : 0 < (m : ℝ) * a.val)
    (h : ∀ j < m, |differences a (p :: p :: I) F (x + j • step p)| ≤ C) :
    |(differences a I F (x + m • step p) - differences a I F x) / ((m : ℝ) * a.val) -
      differences a (p :: I) F x| ≤ (m : ℝ) * a.val * C := by
  let X := fun j : ℕ => x + j • step p
  let g := fun (J : List (Fin n × Fin 3)) (j : ℕ) => differences a J F (X j)
  have hg (J : List (Fin n × Fin 3)) (j : ℕ) :
      g J (j + 1) - g J j = a.val * g (p :: J) j := by
    change differences a J F (X (j + 1)) - differences a J F (X j) = a.val *
      ((differences a J F (X j + step p) - differences a J F (X j)) / a.val)
    rw [show X (j + 1) = X j + step p by simp only [X, succ_nsmul, add_assoc],
      mul_div_cancel₀ _ a.property.ne']
  have h₂ (j : ℕ) (hj : j < m) : |g (p :: I) (j + 1) - g (p :: I) j| ≤ a.val * C := by
    rw [hg, abs_mul, abs_of_pos a.property]
    exact mul_le_mul_of_nonneg_left (h j hj) a.property.le
  simpa only [g, X, zero_smul, add_zero] using secant_bound a.property hC hm (hg I) h₂

/-- Physical length obtained after rounding the prescribed length down
to the lattice. -/
def length (a : Spacing) (t : ℝ) : ℝ := (⌊t / a.val⌋₊ : ℝ) * a.val

theorem length_le (a : Spacing) {t : ℝ} (ht : 0 ≤ t) : length a t ≤ t :=
  (le_div_iff₀ a.property).mp (Nat.floor_le (div_nonneg ht a.property.le))

theorem tendsto_length {a : ℕ → Spacing} (ha : Vanishing a) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => length (a k) t) atTop (𝓝 t) := by
  have hl : Tendsto (fun k => t - (a k).val) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => ?_) (fun k => length_le (a k) ht)
  have h := (div_lt_iff₀ (a k).property).mp (Nat.lt_floor_add_one (t / (a k).val))
  unfold length
  linarith

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
