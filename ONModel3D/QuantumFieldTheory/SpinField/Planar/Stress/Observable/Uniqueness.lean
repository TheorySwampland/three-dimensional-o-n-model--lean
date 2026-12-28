module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the signed Gibbs functional

The candidate bound is tested against the ordinary first absolute moment
on the free cube of radius `4n`. Updating the strict interior reduces this
moment to the prediction at radius `n`. The uniform power saving for
admissible probes absorbs any strictly smaller loss in the density bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian StatisticalMechanics Filter MeasureTheory
open Construction (freeCube prediction_eq_integral)
open scoped Topology

/-- Entrywise domination by the free first moment on each large support cube.
The constant and threshold are independent of the probe. -/
def HasLocalDensityBound (L : Observable → Tensor) (δ : ℝ) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X, IsScalarProbe X →
    DependsOn X (box n : Set Site) →
      |L X i j| ≤ C * (n : ℝ) ^ (3 + δ) * ∫ σ, |X σ| ∂(freeCube n).toMeasure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {X U : Observable}
  {c : Part} {L : Observable → Tensor} {δ η : ℝ}

theorem gibbsAverage_wall {n : ℕ} (hn : 0 < n) (hX : Measurable X)
    (hx : DependsOn X (box n : Set Site)) :
    DependsOn (gibbsAverage (box (n - 1)) X) (↑(box n \ box (n - 1)) : Set Site) := by
  have hb : neighborhood (box (n - 1)) ⊆ box n := by
    simpa only [Nat.sub_add_cancel hn] using Activation.neighborhood_box (n - 1)
  have hh := gibbsAverage_dependsOn hX hx (box (n - 1))
  rwa [Finset.union_eq_left.mpr hb] at hh

theorem prediction_eq_gibbsAverage (hX : Measurable X) (n : ℕ) :
    prediction X n =
      ∫ σ, |gibbsAverage (box (n - 1)) X σ| ∂(freeCube n).toMeasure :=
  prediction_eq_integral hX n

/-- Gibbs compatibility replaces the ordinary local moment by a prediction. -/
theorem IsTensorDual.bound_by_prediction (h : IsTensorDual c U L)
    (hb : HasLocalDensityBound L δ) (i j : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X, IsScalarProbe X →
      DependsOn X (box n : Set Site) →
      |L X i j| ≤ C * (n : ℝ) ^ δ * ((n : ℝ) ^ 3 * prediction X n) := by
  obtain ⟨C, hC, hbound⟩ := hb i j
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with n h₁ hn X hX hx
  have hdep := (gibbsAverage_wall hn hX.bounded.1 hx).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)
  have he := h₁ _ (hX.gibbsAverage _) hdep
  rw [h.gibbs hX, ← prediction_eq_gibbsAverage hX.bounded.1, Real.rpow_add (by positivity),
    Real.rpow_ofNat] at he
  exact he.trans_eq (by ring)

/-- Every probe whose prediction decays with a larger power is annihilated. -/
theorem IsTensorDual.vanishes (h : IsTensorDual c U L) (hb : HasLocalDensityBound L δ)
    (hd : δ < η) (hX : IsScalarProbe X)
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 3 * prediction X n ≤ C * (n : ℝ) ^ (-η)) :
    L X = 0 := by
  ext i j
  obtain ⟨A, hA, hpred⟩ := h.bound_by_prediction hb i j
  obtain ⟨C, _, hsave⟩ := hs
  obtain ⟨r, hr⟩ := hX.supported
  have ht : Tendsto (fun n : ℕ => (A * C) * (n : ℝ) ^ (δ - η)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_sub, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp tendsto_natCast_atTop_atTop).const_mul (A * C)
  change L X i j = 0
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [hpred, hsave, eventually_ge_atTop r, eventually_gt_atTop 0] with n hn hs hr' hn'
  refine (hn _ hX (dependsOn_box_mono hr' hr)).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A * (n : ℝ) ^ δ)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add (by positivity)]
  ring

theorem IsTensorDual.of_powerSaving {w : ℕ → ℝ} {t : ℝ}
    (h : IsTensorDual c U L) (hb : HasLocalDensityBound L δ) (hd : δ < η)
    (hU : IsScalarProbe U) (hX : IsScalarProbe X) (hs : PowerSaving ν Δ c U w η X t) :
    L X = t • polarization c := by
  obtain ⟨C, hC, hsave⟩ := hs
  have hv : L (X - t • U) = 0 := by
    apply h.vanishes hb hd (hX.sub (hU.smul t))
    refine ⟨C, hC, ?_⟩
    filter_upwards [hsave] with n hn
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hn
  rw [h.map_sub hX (hU.smul t), h.map_smul hU, h.normalized] at hv
  exact sub_eq_zero.mp hv

/-- One exponent, common to both cubic types, gives uniqueness among signed
Gibbs functionals with any strictly smaller loss in their local density bound. -/
theorem Calibrated.unique_dualTensor (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : Part, ∀ L : Observable → Tensor,
      IsTensorDual c (template Δ B z (D.base c) (polarization c)) L →
      ∀ δ : ℝ, δ < η → HasLocalDensityBound L δ →
        ∀ X, IsScalarProbe X → L X = dualTensor D c X := by
  obtain ⟨η, hη, hc⟩ := h
  have hcal : Calibrated ν Δ B z D := ⟨η, hη, hc⟩
  refine ⟨η, hη, ?_⟩
  intro c L hL δ hd hb X hX
  apply hL.ext_on_scalar (hcal.isTensorDual hν c) _ hX
  intro Y hY
  rw [hcal.dualTensor_admissible hY]
  have hs : PowerSaving ν Δ c (template Δ B z (D.base c) (polarization c))
      (D.factor c) η Y (D.coefficient c Y) :=
    ((hc c).2.2.2.2.2.2.2 Y hY _).mp rfl
  exact hL.of_powerSaving hb hd (template_scalar _ _ _ _ _) hY.scalar hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
