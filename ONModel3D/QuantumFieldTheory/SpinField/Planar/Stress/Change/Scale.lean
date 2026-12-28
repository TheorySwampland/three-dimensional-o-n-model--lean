module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-!
# Ratios for the two cubic components

Changing the external normalization leaves the magnetic unit and the
reference stencils intact. Only a growing stencil also changes its
internal factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Calibration} {l : Part → ℝ} {a : ℕ → Spacing}

/-- Inverse mesh, rounded as in the lattice observable. -/
theorem tendsto_resolution (ha : Vanishing a) :
    Tendsto (fun k => resolution (a k)) atTop atTop := by
  have ht : Tendsto (fun k => (a k).val) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun k => (a k).property⟩
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [(tendsto_inv_nhdsGT_zero.comp ht).eventually
    (eventually_ge_atTop ((n : ℝ) + 1))] with k hk
  change (n : ℝ) + 1 ≤ (a k).val⁻¹ at hk
  have hn : (n : ℝ) ≤ (round (a k).val⁻¹ : ℤ) := by
    linarith [sub_half_lt_round (a k).val⁻¹]
  have hn' : (n : ℤ) ≤ round (a k).val⁻¹ := by exact_mod_cast hn
  exact_mod_cast hn'.trans (Int.self_le_toNat _)

theorem fits_constantNormalization {W : Width} :
    Fits (constantNormalization D l) a W ↔ Fits D a W := by
  cases W <;> rfl

theorem allowed_constantNormalization {s : Slot} :
    Allowed (constantNormalization D l) a s ↔ Allowed D a s := by
  cases s with
  | tensor A W =>
    exact and_congr_right fun _ => forall_congr' fun _ => fits_constantNormalization
  | _ => rfl

theorem coefficient_constantNormalization (D : Calibration) (l : Part → ℝ) (s : Slot) :
    coefficient (constantNormalization D l) s = coefficient D s := by
  cases s <;> rfl

/-- The relative multiplier is spatially constant, even for a moving stencil. -/
def partRatio (D : Calibration) (l : Part → ℝ) (a : Spacing) (k : ℕ)
    (c : Part) (W : Width) : ℝ :=
  D.factor c (resolution a) / l c * match W with
    | .growing R => l c / D.factor c (R k).val
    | _ => 1

theorem tendsto_partRatio (hp : ∀ c, 0 < l c)
    (hw : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)))
    (ha : Vanishing a) (c : Part) {W : Width} (hW : Fits D a W) :
    Tendsto (fun k => partRatio D l (a k) k c W) atTop (𝓝 1) := by
  have hn := (hp c).ne'
  have h : Tendsto (fun k => D.factor c (resolution (a k)) / l c) atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_self hn] using
      ((hw c).comp (tendsto_resolution ha)).div_const (l c)
  cases W with
  | growing R =>
    have hr := (hw c).comp (tendsto_PNat_val_atTop_atTop.comp hW.1)
    have h' : Tendsto (fun k => l c / D.factor c (R k).val) atTop (𝓝 1) := by
      simpa only [Function.comp_def, div_self hn] using!
        (tendsto_const_nhds (x := l c)).div hr hn
    simpa only [partRatio, mul_one] using h.mul h'
  | _ => simpa only [partRatio, mul_one] using h

theorem multiplier_change (hD : ∀ c n, 0 < D.factor c n)
    (a : Spacing) (c : Part) :
    multiplier (constantNormalization D l) a c =
      D.factor c (resolution a) / l c * multiplier D a c := by
  simp only [multiplier, constantNormalization, div_eq_mul_inv]
  have h := (hD c (resolution a)).ne'
  rw [show ∀ x y w : ℝ, x * y * (w * x⁻¹) = x * x⁻¹ * (w * y) by
    intros; ring, mul_inv_cancel₀ h, one_mul]

/-- Exact change for a single component before taking expectations. -/
theorem readPart_change (hD : ∀ c n, 0 < D.factor c n)
    (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (k : ℕ)
    (A : Tensor) (c : Part) (W : Width) :
    readPart Δ B z (constantNormalization D l) a k A c W =
      partRatio D l a k c W • readPart Δ B z D a k A c W := by
  cases W with
  | growing R =>
    simp only [readPart, multiplier_change hD, partRatio, smul_smul]
    change (_ * _ * l c) • _ = _
    congr 1
    have hn := (hD c (R k).val).ne'
    rw [mul_assoc _ (multiplier D a c)]
    rw [mul_assoc, mul_left_comm (l c / _), div_mul_cancel₀ _ hn]
  | _ =>
    simp only [readPart, multiplier_change hD, partRatio, mul_one, mul_smul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
