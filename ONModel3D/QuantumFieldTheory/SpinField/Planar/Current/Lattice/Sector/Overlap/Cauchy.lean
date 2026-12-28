module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Invariant

/-!
# Invariant factors do not see a vanishing folded reading

The pairing with the far source is a positive functional on folded words
with an invariant factor. By the Cauchy inequality an invariant factor with
a bounded second-order prediction keeps a vanishing reading at zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Displacement.Fold (Positive)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T Q : ℕ → Observable} {a b N : ℕ}
  {η B : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The Cauchy inequality for the normalized pairing. -/
theorem ratio_square (hν : IsFreeBoundaryState betaChi ν) {j : ℕ} (hT : Positive (T j))
    (hQ : Continuous (Q j)) (hi : Invariant (Q j)) :
    ratio ν a b r h (T * Q) j ^ 2 ≤ ratio ν a b r h T j * ratio ν a b r h (T * Q ^ 2) j := by
  have hs : Positive (far ν a b (r j) (h j)) :=
    (Displacement.Fold.both_positive ν (le_refl (3 * r j)) (2 * a + 1) (2 * b + 1)).turn (h j)
  have hh := square_le hν (hT.mul hs) hQ hi
  have e₁ : (∫ σ, (T j * far ν a b (r j) (h j)) σ * Q j σ ∂ν.toMeasure) =
      ∫ σ, (T * Q) j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => mul_right_comm _ _ _)
  have e₂ : (∫ σ, (T j * far ν a b (r j) (h j)) σ * Q j σ ^ 2 ∂ν.toMeasure) =
      ∫ σ, (T * Q ^ 2) j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => mul_right_comm _ _ _)
  rw [e₁, e₂] at hh
  unfold ratio
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem ratio_mul_tendsto (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hN : 2 ≤ N) (hT : ∀ᶠ j in atTop, Positive (T j))
    (hQ : ∀ j, Continuous (Q j)) (hi : ∀ j, Invariant (Q j))
    (hs : ∀ᶠ j in atTop, DependsOn ((T * Q ^ 2) j) (box (N * r j) : Set Site))
    (hp : ∀ᶠ j in atTop, prediction ((T * Q ^ 2) j) (N * r j) ≤ B)
    (h₀ : Tendsto (ratio ν a b r h T) (hyperfilter ℕ) (𝓝 0)) :
    Tendsto (ratio ν a b r h (T * Q)) (hyperfilter ℕ) (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := he.pairing hν ht
  let D := C * (N : ℝ) ^ 2 * B
  have hb : ∀ᶠ j in atTop, ratio ν a b r h (T * Q) j ^ 2 ≤ ratio ν a b r h T j * D := by
    filter_upwards [hT, hs, hp, hc, eventually_gt_atTop (8 * N)] with j hTj hsj hpj hcj hj
    have hr := he.large j
    have hd := he.distant j
    have hr₀ : (0 : ℝ) < r j := by exact_mod_cast (by omega : 0 < r j)
    have hbd : IsBoundedObservable ((T * Q ^ 2) j) :=
      .of_continuous (hTj.continuous.mul ((hQ j).pow 2))
    have hq := hcj (N * r j) (by nlinarith) (by nlinarith) _ hbd hsj
    have hm := he.amount_pos j
    have hu : ratio ν a b r h (T * Q ^ 2) j ≤ D := by
      unfold ratio
      rw [div_le_iff₀ (by positivity)]
      refine (le_abs_self _).trans (hq.trans ?_)
      have e : ((N * r j : ℕ) : ℝ) / r j = N := by
        push_cast
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpj (by positivity))
        (sq_nonneg _)
    exact (ratio_square hν hTj (hQ j) (hi j)).trans
      (mul_le_mul_of_nonneg_left hu (ratio_nonneg hν hTj))
  have hz : Tendsto (fun j => ratio ν a b r h T j * D) (hyperfilter ℕ) (𝓝 0) := by
    simpa only [zero_mul] using h₀.mul_const D
  have hsq := squeeze_zero' (.of_forall fun j => sq_nonneg _) (hyper_le hb) hz
  have hr := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hr
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
