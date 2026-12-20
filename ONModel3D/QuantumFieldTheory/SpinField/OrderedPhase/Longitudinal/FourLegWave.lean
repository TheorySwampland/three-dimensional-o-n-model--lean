module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FourLeg
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitLimit
import Mathlib.Tactic.FieldSimp

/-! Four-leg comparison on the half-open dyadic cube in longitudinal-zero/short.md,
line 15 and os/vector/shear.md, lines 35–49. Only the nonnegative decay bound
is summed over the larger centered box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram PolynomialField
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open Spectral (corr integral_sq_sum_eq_corr abs_corr_decay)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem cellSites_subset_box (n : ℕ) :
    Finset.univ.image (site n) ⊆ box (2^n) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
  change -((2^n : ℕ) : ℤ) ≤ ((i k).val : ℤ) ∧ ((i k).val : ℤ) ≤ ((2^n : ℕ) : ℤ)
  exact ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _),
    Int.ofNat_le.mpr (i k).isLt.le⟩

private theorem full_square_eq_corr (hr : IsReflectionPositiveState ν.toMeasure)
    (U : C(Spin N,ℝ)) (hU : (∫ σ, U (σ 0) ∂ν.toMeasure) = 0) (n : ℕ) :
    (∫ σ, (fullSample ν U n σ)^2 ∂ν.toMeasure) =
      (∑ x ∈ Finset.univ.image (site n), ∑ y ∈ Finset.univ.image (site n),
        corr ν U (y-x)) / ((2 : ℝ)^n)^5 := by
  let S := Finset.univ.image (site n)
  have he (σ : SpinConfiguration N) : fullSample ν U n σ =
      ((2 : ℝ)^n)^(-(5 : ℝ)/2) * ∑ x ∈ S, 1 * U (σ x) := by
    simp only [fullSample, weightedSample, hU, sub_zero, S, Finset.sum_image (site_injective n).injOn]
  simp only [he, mul_pow, integral_const_mul]
  rw [integral_sq_sum_eq_corr hr.stationary U S (fun _ => 1),
    ← Real.rpow_mul_natCast (by positivity),
    show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div]
  simp only [one_mul, S]

private theorem cell_decay_sq_le (n : ℕ) :
    (∑ x ∈ Finset.univ.image (site n), ∑ y ∈ Finset.univ.image (site n),
      1 / (1 + dist x y)^2) ≤
    ∑ x ∈ box (2^n), ∑ y ∈ box (2^n), 1 / (1 + dist x y)^2 := by
  have hs := cellSites_subset_box n
  calc
    _ ≤ ∑ x ∈ Finset.univ.image (site n), ∑ y ∈ box (2^n), 1 / (1 + dist x y)^2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem tendsto_square_of_fourLeg (hr : IsReflectionPositiveState ν.toMeasure)
    (U Y : C(Spin N,ℝ)) (hU : (∫ σ, U (σ 0) ∂ν.toMeasure) = 0)
    (hY : (∫ σ, Y (σ 0) ∂ν.toMeasure) = 0)
    (hfour : ∀ x : Site, |corr ν U x| ≤ (corr ν Y x)^2) :
    Tendsto (fun n => ∫ σ, (fullSample ν U n σ)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  let B := (375 * corr ν Y 0)^2
  have hB : 0 ≤ B := sq_nonneg _
  have hd (x y : Site) : corr ν U (y-x) ≤ B * (1 / (1 + dist x y)^2) := by
    refine (le_abs_self _).trans ((hfour (y-x)).trans ?_)
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_corr_decay hr Y hY (y-x)) 2
    rw [sq_abs, dist_zero_right, ← dist_eq_norm, dist_comm y x] at h
    exact h.trans_eq (by rw [div_mul_eq_mul_div, div_pow, one_div, ← div_eq_mul_inv])
  obtain ⟨C, _, hC⟩ := exists_box_decay_sq_bound
  have ht : Tendsto (fun n : ℕ => B * C / (2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  intro n
  have hc : (∑ x ∈ box (2^n), ∑ y ∈ box (2^n), 1 / (1 + dist x y)^2) ≤
      C * ((2 : ℝ)^n)^4 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hC (2^n) (Nat.succ_le_of_lt (by positivity))
  rw [full_square_eq_corr hr U hU n, div_le_iff₀ (by positivity)]
  calc
    _ ≤ B * (∑ x ∈ Finset.univ.image (site n), ∑ y ∈ Finset.univ.image (site n),
        1 / (1 + dist x y)^2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hd x y
    _ ≤ B * (C * ((2 : ℝ)^n)^4) :=
      mul_le_mul_of_nonneg_left ((cell_decay_sq_le n).trans hc) hB
    _ = _ := by field_simp

theorem wave_zero_of_fourLeg {β : ℝ} {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hw : HasWave (encode N) ν W)
    (hr : IsReflectionPositiveState ν.toMeasure) (U Y : C(Spin N,ℝ))
    (hdeg : DegreeLE 4 (⇑U)) (hU : (∫ σ, U (σ 0) ∂ν.toMeasure) = 0)
    (hY : (∫ σ, Y (σ 0) ∂ν.toMeasure) = 0)
    (hfour : ∀ x : Site, |corr ν U x| ≤ (corr ν Y x)^2) : W U = 0 := by
  have h := tendsto_nhds_unique (tendsto_full_square he hβ hw hdeg)
    (tendsto_square_of_fourLeg hr U Y hU hY hfour)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right unitNewton_pos.ne'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
