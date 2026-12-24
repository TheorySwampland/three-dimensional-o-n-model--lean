module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Dyadic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum

/-! The dyadic bound for a row of B_{|x-x'|∞}. Rounding occurs only in
the choice of the next shell. The integer radius of a lattice displacement
equals its distance exactly, including at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {ε C : ℝ}

def radius (z : Site) : ℕ := ⌈‖z‖⌉₊

theorem radius_sub (x y : Site) : (radius (x - y) : ℝ) = dist x y := by
  obtain ⟨L, hL⟩ := Scalar.exists_distance (x - y)
  rw [dist_zero_right] at hL
  rw [dist_eq_norm, radius, hL, Nat.ceil_natCast]

theorem radius_le {z : Site} {n : ℕ} : radius z ≤ n ↔ z ∈ box n := by
  rw [radius, Nat.ceil_le, Critical.mem_box_norm]

def envelope (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Site) : ℝ :=
  mass ν (radius z) / (box (radius z)).card

theorem envelope_nonneg (hν : IsFreeBoundaryState β ν) (z : Site) :
    0 ≤ envelope ν z := div_nonneg (mass_pos hν _).le (Nat.cast_nonneg _)

/-- The side of the enclosing cube is at most twice the side used in B. -/
theorem volume_shell {z : Site} {n : ℕ} (hz : z ∉ box (n / 2)) :
    (box n).card ≤ 8 * (box (radius z)).card := by
  have h : n / 2 < radius z := lt_of_not_ge (mt radius_le.mp hz)
  rw [Pressure.box_card, Pressure.box_card, show 8 = 2^3 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem shell_le (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    ∑ z ∈ box n \ box (n/2), envelope ν z ≤ 8 * mass ν n := by
  have hc : 0 < ((box n).card : ℝ) := Nat.cast_pos.mpr (card_box_pos _)
  have hm := (mass_pos hν n).le
  have hb (z : Site) (hz : z ∈ box n \ box (n/2)) :
      envelope ν z ≤ 8 * mass ν n / (box n).card := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    have hv : ((box n).card : ℝ) ≤ 8 * (box (radius z)).card := by
      exact_mod_cast volume_shell hz₂
    rw [envelope, div_le_div_iff₀ (Nat.cast_pos.mpr (card_box_pos _)) hc]
    calc
      _ ≤ mass ν n * (8 * (box (radius z)).card) :=
        mul_le_mul (mass_mono hν (radius_le.mpr hz₁)) hv hc.le hm
      _ = _ := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)).trans ?_
  rw [mul_div_cancel₀ _ hc.ne']

theorem sum_box_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (h : Regular (mass ν) ε C R) :
    ∑ z ∈ box R, envelope ν z ≤ rowConstant ε C * mass ν R := by
  apply dyadic_sum (F := fun n => ∑ z ∈ box n, envelope ν z) he hc (mass_pos hν R).le h
  · have hb (z : Site) (hz : z ∈ box 0) : envelope ν z ≤ mass ν R := by
      have hr := Nat.eq_zero_of_le_zero (radius_le.mpr hz)
      rw [envelope, hr, Pressure.box_card]
      simpa using mass_mono hν (Nat.zero_le R)
    simpa [Pressure.box_card] using Finset.sum_le_card_nsmul _ _ _ hb
  · intro n _ _
    rw [← Finset.sum_sdiff (Critical.Cut.box_subset (Nat.div_le_self n 2))]
    exact add_le_add_left (shell_le hν n) _

theorem row_le (hν : IsFreeBoundaryState β ν) (he : 0 < ε) (hc : 1 ≤ C)
    (h : Regular (mass ν) ε C R) {D : Finset Site} {x : Site}
    (hd : ∀ y ∈ D, x - y ∈ box R) :
    ∑ y ∈ D, envelope ν (x - y) ≤ rowConstant ε C * mass ν R := by
  have hinj : Set.InjOn (fun y => x - y) (D : Set Site) :=
    fun _ _ _ _ heq => sub_right_injective heq
  rw [← Finset.sum_image (f := envelope ν) hinj]
  refine le_trans ?_ (sum_box_le hν he hc h)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => envelope_nonneg hν _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact hd y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail
end
