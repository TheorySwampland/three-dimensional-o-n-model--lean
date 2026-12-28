module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mixed

/-! The rounded observation count dominates the number of cells in the
fivefold enlarged patch. Both adjacent spacings use one schedule,
indexed by the larger of the two lattice radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {α κ A : ℝ}

theorem depth_tendsto (hs : Parameters α κ) (hA : 0 < A) :
    Tendsto (fun m => Mesh.depth A (reportScale α κ m)) atTop atTop := by
  have h := (reportScale_bound hs.alpha hs.kappa).tendsto_log
  have h₁ : Tendsto (fun m => 1 + Real.log (1 / reportScale α κ m)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) h
  exact (tendsto_rpow_atTop hA).comp h₁

theorem depth_power (hs : Parameters α κ) (hA : 0 < A)
    {q : ℝ} (hq : 0 ≤ q) (hsmall : κ * A * q < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, C * Mesh.depth A (reportScale α κ m) ^ q ≤ (reportSize α m : ℝ) := by
  have hL : Tendsto (fun m => (reportSize α m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Mesh.tendsto_size hs.alpha)
  have hv := (tendsto_rpow_atTop (sub_pos.mpr hsmall)).comp hL
  filter_upwards [hL.eventually_ge_atTop 1, hv.eventually_ge_atTop (C * 2 ^ (A * q))]
    with m hm hh
  let L := (reportSize α m : ℝ)
  have h₀ : 0 < L := zero_lt_one.trans_le hm
  have h₁ : 1 ≤ L ^ κ := Real.one_le_rpow hm hs.kappa.le
  change C * 2 ^ (A * q) ≤ L ^ (1 - κ * A * q) at hh
  have hu : 1 + L ^ κ ≤ 2 * L ^ κ := by linarith
  rw [Mesh.depth, reportScale_log, ← Real.rpow_mul
    (by positivity : 0 ≤ 1 + (reportSize α m : ℝ) ^ κ)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans
    (show 1 ≤ 1 + L ^ κ by linarith)) hu (mul_nonneg hA.le hq)) hC).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h₀.le,
    ← mul_assoc κ A q, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg h₀.le (κ * A * q))).trans_eq ?_
  rw [← Real.rpow_add h₀, sub_add_cancel, Real.rpow_one]

theorem fits (hs : Parameters α κ) (hA : 0 < A) (hsize : κ * A * 3 < 1)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, C * Mesh.depth A (reportScale α κ m) ^ 3 ≤ (reportSize α m : ℝ) := by
  simpa only [Real.rpow_ofNat] using depth_power hs hA (by norm_num : (0:ℝ) ≤ 3) hsize hC

theorem eventually_fits (W : Grid.Window) (k : ℕ) (hs : Parameters α κ)
    (hA : 0 < A) (hsize : κ * A * 3 < 1) {a D q : ℝ}
    (ha : 0 ≤ a) (hD : 1 ≤ D) (hq : 0 ≤ q) :
    ∀ᶠ m : ℕ in atTop,
      let M := Mesh.depth A (reportScale α κ m)
      let L := reportSize α m
      65536 ≤ M ∧ 4 * M ≤ Real.exp (L : ℝ) ∧
      patchCapacity k * (4 * M) ^ 3 ≤ (L : ℝ) ∧
      Real.exp (-(L : ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)) ∧ PriceAt k W L := by
  have hc := patchCapacity_pos k
  filter_upwards [(depth_tendsto hs hA).eventually_ge_atTop 65536,
    fits hs hA hsize (by positivity : 0 ≤ patchCapacity k * 4 ^ 3),
    fits hs hA hsize ha, fits hs hA hsize (by norm_num : (0 : ℝ) ≤ 4),
    (Mesh.tendsto_size hs.alpha).eventually (eventually_price W k)] with m hm hb he hd hp
  let M := Mesh.depth A (reportScale α κ m)
  change 65536 ≤ M at hm
  have ht : 1 ≤ M := by linarith only [hm]
  have hu : M ≤ M ^ 3 := le_self_pow₀ ht (by decide)
  refine ⟨hm, ?_, ?_, ?_, hp⟩
  · exact ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans hd).trans
      (by linarith only [Real.add_one_le_exp (reportSize α m : ℝ)])
  · rw [mul_pow, ← mul_assoc]
    exact hb
  refine (Real.exp_le_exp.mpr (neg_le_neg
    ((mul_le_mul_of_nonneg_left hu ha).trans he))).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow ht hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
