module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Potter

/-!
# Predictions of one spin above and below the resolution

At a radius below the resolution the prediction of a normalized spin
grows with a power below one. Above the resolution it decays with a power
above one half. The second bound compares the magnetic units at two
spacings.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base base base_bounded spin_point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem mesh_bot : Tendsto mesh atTop atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  exact (mesh_vanishing.eventually_le_const b.property).mono fun n hn => hn

/-- Below the resolution, for every positive radius. -/
theorem spin_below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 2, ∀ n : ℕ, 1 ≤ n → n ≤ r →
      prediction (base z (mesh r) (.inl i)) n ≤ A * ((r : ℝ) / n) ^ (7 / 8 : ℝ) := by
  obtain ⟨A, hA, ha⟩ := spin_point hν hS h ht (γ := 7 / 8) (by linarith only [h.upper])
    (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [mesh_bot.eventually ha, eventually_gt_atTop 0] with r hr hr₀ i n hn hnr
  have hr₁ : (0 : ℝ) < r := by exact_mod_cast hr₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := (hr i).1 n hn (by
    rw [mesh_val hr₀, inv_mul_le_iff₀ hr₁, mul_one]
    exact_mod_cast hnr)
  rwa [mesh_val hr₀, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_inv,
    inv_inv, ← div_eq_mul_inv] at hp

/-- Above the resolution, with a power above one half. -/
theorem spin_above (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) :
    ∃ θ A : ℝ, 1 / 2 < θ ∧ θ < 1 ∧ 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 2, ∀ n : ℕ, r ≤ n →
      prediction (base z (mesh r) (.inl i)) n ≤ A * ((r : ℝ) / n) ^ θ := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_between h.lower
  have hθ₀ : 0 ≤ θ := by linarith only [hθ]
  obtain ⟨A, hA, ha⟩ := spin_below hν hS h ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine ⟨θ, 2 ^ θ * 2 * A, hθ, by linarith only [hθ', h.upper], by positivity, ?_⟩
  filter_upwards [mesh_bot.eventually (Stress.Fixed.Construction.SmallWindow.magnetic_potter
    hν hS h hθ₀ hθ'), eventually_ge_atTop (max N 1)] with r hr hrN i n hn
  have hr₀ : 0 < r := by omega
  have hn₀ : 0 < n := by omega
  have hr₁ : (0 : ℝ) < r := by exact_mod_cast hr₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hle : mesh n ≤ mesh r := by
    change (mesh n).val ≤ (mesh r).val
    rw [mesh_val hn₀, mesh_val hr₀]
    exact inv_anti₀ hr₁ (by exact_mod_cast hn)
  have hz := hr (mesh n) hle
  rw [mesh_val hn₀, mesh_val hr₀] at hz
  have hp := hN n (by omega) i n (by omega) le_rfl
  rw [div_self hn₁.ne', Real.one_rpow, mul_one] at hp
  let X : Observable := fun σ => (σ 0).val i
  have he (k : ℕ) : prediction (base z (mesh k) (.inl i)) n =
      (z (mesh k)).val * prediction X n := by
    rw [show base z (mesh k) (.inl i) = (z (mesh k)).val • X from rfl, prediction_smul,
      abs_of_pos (z (mesh k)).property]
  have hq := prediction_nonneg X n
  rw [he] at hp ⊢
  have hz' : (z (mesh r)).val ≤ 2 ^ θ * 2 * ((r : ℝ) / n) ^ θ * (z (mesh n)).val := by
    rw [Real.inv_rpow hr₁.le, inv_mul_le_iff₀ (by positivity)] at hz
    refine hz.trans_eq ?_
    rw [Real.inv_rpow hn₁.le, Real.div_rpow hr₁.le hn₁.le]
    ring
  calc
    _ ≤ (2 ^ θ * 2 * ((r : ℝ) / n) ^ θ * (z (mesh n)).val) * prediction X n :=
      mul_le_mul_of_nonneg_right hz' hq
    _ = 2 ^ θ * 2 * ((r : ℝ) / n) ^ θ * ((z (mesh n)).val * prediction X n) := by ring
    _ ≤ 2 ^ θ * 2 * ((r : ℝ) / n) ^ θ * A := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- One bond in units of the resolution. -/
theorem bond_all (hp : BoundedPrediction) : ∃ B : ℝ, 0 < B ∧ ∀ (z : Spacing → Spacing) (r : ℕ),
    0 < r → ∀ i : Fin 3, ∀ n : ℕ, 1 ≤ n →
      prediction (base z (mesh r) (.inr i)) n ≤ B * ((r : ℝ) / n) ^ 2 := by
  obtain ⟨B, hB, hb⟩ := Lattice.Bound.bond_point hp
  refine ⟨B, hB, fun z r hr i n hn => ?_⟩
  have hr₁ : (0 : ℝ) < r := by exact_mod_cast hr
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (hb (mesh r) z i).1 n hn
  rw [mesh_val hr, Real.rpow_neg (by positivity), Real.rpow_two] at h
  refine h.trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
