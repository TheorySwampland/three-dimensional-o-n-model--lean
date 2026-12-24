module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Bond
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Light
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The light families of an insensitive reading: its distances to the means over
single spins, and its products with the differences of a test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (sample Within)
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Ψ : ℕ → SpinConfiguration N → ℝ} {g : RealTest} {q δ : ℝ} {M : ℕ}

theorem memLp_bounded {F : SpinConfiguration N → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ σ, |F σ| ≤ C) (p : ℝ≥0∞) : MemLp F p ν.toMeasure :=
  MemLp.of_bound hF.aestronglyMeasurable C (.of_forall hC)

/-- A test function vanishes at the sites outside the box of its support. -/
theorem sample_outside (hg : Within M g) {R : ℕ} (hR : 1 ≤ R) {x : Site} (hx : x ∉ box (M * R)) :
    sample R g x = 0 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  rw [PhaseDiagram.Pressure.box_mem_iff, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine hg _ ⟨i, ?_⟩
  have h1 : ((M * R : ℕ) : ℤ) < |x i| := by
    rcases abs_cases (x i) with h | h <;> omega
  have h2 : (M:ℝ) * R < |(x i : ℝ)| := by exact_mod_cast h1
  change (M:ℝ) < |(x i : ℝ) / R|
  rwa [abs_div, abs_of_pos hR0, lt_div_iff₀ hR0]

/-- The differences of a test function along the bonds. -/
theorem exists_sample_step (g : RealTest) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ (x : Site)
    (i : Fin 3), |sample R g x - sample R g (x + stride i)| ≤ C / R := by
  obtain ⟨C, hC, h⟩ :=
    QuantumFieldTheory.SpinField.OrderedPhase.Wick.exists_test_lipschitz_bound g
  refine ⟨C, hC.le, fun R hR x i => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  refine (h _ _).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_) hC.le
  change |(x j : ℝ) / R - ((x + stride i) j : ℤ) / R| ≤ _
  have h1 : |((stride i j : ℤ) : ℝ)| ≤ 1 := by
    rcases stride_apply i j with h | h <;> simp [h]
  rw [← sub_div, Pi.add_apply, Int.cast_add, sub_add_cancel_left, abs_div, abs_neg, abs_of_pos hR0,
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) h1

/-- The distances of a reading to its means over the spins at shifted sites. -/
theorem isLight_blur (hΨ : IsInsensitive E ν Ψ) (hq : 1 ≤ q) {C : ℝ}
    (hC : ∀ R : ℕ, 1 ≤ R → (∑ x ∈ box ((M + 2) * R), change ν q (Ψ R) x) / (R:ℝ) ^ 3 ≤
      C * (R:ℝ) ^ (-δ)) {M' : ℕ} (hM : M' ≤ M + 1) (v : Site)
    (hv : ∀ {n m : ℕ}, n + 1 ≤ m → ∀ x ∈ box n, x + v ∈ box m) :
    IsLight ν q δ M' fun R x σ => Ψ R σ - blur (x + v) (Ψ R) σ := by
  refine ⟨C, (eventually_ge_atTop 1).mono fun R hR => ⟨fun x _ => ?_, le_trans ?_ (hC R hR)⟩⟩
  · obtain ⟨B, hB⟩ := hΨ.bounded R
    exact memLp_bounded ((hΨ.measurable R).sub (measurable_blur (hΨ.measurable R) _)) (C := B + B)
      (fun σ => (abs_sub _ _).trans (add_le_add (hB σ) (abs_blur_le hB _ σ))) _
  · obtain ⟨B, hB⟩ := hΨ.bounded R
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (Finset.sum_le_sum fun x _ => integral_blur_sub_le (hΨ.measurable R) hB hq (x + v)).trans ?_
    have hj : Function.Injective fun x : Site => x + v := add_left_injective v
    have h1 : M' * R + 1 ≤ (M + 2) * R := by nlinarith
    rw [← Finset.sum_image (f := fun x => change ν q (Ψ R) x) fun x _ y _ h => hj h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => change_nonneg ν q _ x
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hv h1 x hx

/-- The product of a reading with the differences of a test function. -/
theorem isLight_step (hΨ : IsInsensitive E ν Ψ) (hq : 1 ≤ q) (g : RealTest) (i : Fin 3) (M : ℕ) :
    IsLight ν q 1 M fun R x σ => (sample R g x - sample R g (x + stride i)) * Ψ R σ := by
  obtain ⟨C, hC0, hC⟩ := exists_sample_step g
  obtain ⟨K, hK⟩ := hΨ.moment q hq
  have hq0 : 0 ≤ q := by linarith
  have hK0 : 0 ≤ K := (integral_nonneg fun σ => by positivity).trans (hK 1 le_rfl)
  refine ⟨(2 * M + 1) ^ 3 * (C ^ q * K), (eventually_ge_atTop 1).mono fun R hR => ⟨fun x _ => ?_, ?_⟩⟩
  · obtain ⟨B, hB⟩ := hΨ.bounded R
    exact (memLp_bounded (hΨ.measurable R) hB _).const_mul _
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith
  have h1 (x : Site) : ∫ σ, |(sample R g x - sample R g (x + stride i)) * Ψ R σ| ^ q ∂ν.toMeasure ≤
      C ^ q * K * (R:ℝ) ^ (-1 : ℝ) := by
    have e : ∀ σ, |(sample R g x - sample R g (x + stride i)) * Ψ R σ| ^ q =
        |sample R g x - sample R g (x + stride i)| ^ q * |Ψ R σ| ^ q := fun σ => by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp only [e, integral_const_mul]
    have h2 : |sample R g x - sample R g (x + stride i)| ^ q ≤ C ^ q * (R:ℝ) ^ (-1 : ℝ) := by
      refine (Real.rpow_le_rpow (abs_nonneg _) (hC R hR x i) hq0).trans ?_
      rw [Real.div_rpow hC0 hR0.le, div_eq_mul_inv, ← Real.rpow_neg hR0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
        (by positivity)
    calc _ ≤ C ^ q * (R:ℝ) ^ (-1 : ℝ) * K :=
          mul_le_mul h2 (hK R hR) (integral_nonneg fun σ => by positivity) (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (2 * M + 1) ^ 3 * (R:ℝ) ^ 3 * (C ^ q * K * (R:ℝ) ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_box_le hR M) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
