module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Sector.Linear
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Chart

/-! Each section site contributes at most three bonds to the reference
pressure. The one-site sector estimate therefore gives arbitrary slopes
for the gain, with constants uniform in the temperature interval. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape

open Filter Pressure
open FixedCenter.Large.Charge
open FixedCenter.Large.Response (abs_inner_spin_le)
open Stiffness.Slab (Plate fieldPotential)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {M : ℕ} [NeZero M]

theorem potential_le (hβ : 0 ≤ β) (i : Fin N) (σ : Plate M → Spin N) :
    fieldPotential β i 0 M σ ≤ 2 * β * (M : ℝ) ^ 2 := by
  rw [Section.fieldPotential_eq]
  calc
    _ ≤ ∑ _x : Plate M, β * 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [zero_mul, add_zero, Section.lateral, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2)]
      exact mul_le_mul_of_nonneg_left (add_le_add (abs_le.mp (abs_inner_spin_le _ _)).2
        (abs_le.mp (abs_inner_spin_le _ _)).2) hβ
    _ = _ := by simp [Plate, sq]; ring

theorem reference_level (hβ : 0 ≤ β) (hij : i ≠ j) (M : ℕ) [NeZero M] :
    level β (fun _ : Plate M => (plane hij).turn) 0 (fieldPotential β i 0 M) ≤
      Real.exp (3 * β * (M : ℝ) ^ 2) := by
  let T := fun _ : Plate M => (plane hij).turn
  let V := fieldPotential β i 0 M
  let K := layerKernel β T 0 V
  have hn := top_le (bounded_norm (μ := LeeYang.prior (Plate M) N) K)
  simp at hn
  refine hn.trans ((K.norm_le (Real.exp_pos _).le).mpr fun p => ?_)
  have hu : (∑ x, ⟪(p.1 x).val, (p.2 x).val⟫_ℝ) ≤ (M : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ =>
      (abs_le.mp (abs_inner_spin_le _ _)).2).trans_eq ?_
    simp [Plate, sq]
  unfold K
  rw [layerKernel_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold V
  linarith only [potential_le hβ i p.1, potential_le hβ i p.2, mul_le_mul_of_nonneg_left hu hβ]

theorem reference (hβ : 0 ≤ β) (hij : i ≠ j) : bulk β hij 0 0 ≤ 3 * β := by
  refine le_of_tendsto' (Section.tendsto hβ hij 0 0) fun m => ?_
  have hl := Real.log_le_log (level_pos hβ _ _ _) (reference_level hβ hij (m + 1))
  rw [Real.log_exp] at hl
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2)).mpr hl

theorem linear (hij : i ≠ j) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc b B, Linear (gain β hij 0) d C := by
  obtain ⟨A, hA, ha⟩ := Sector.linear (B := B) hij hb d
  refine ⟨A + 7 * B, by positivity, fun β hβ t => ?_⟩
  have hp := hb.le.trans hβ.1
  unfold gain
  linarith only [ha β hβ t, Section.one_le hp hij 0 t, reference hp hij, hβ.2]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape
