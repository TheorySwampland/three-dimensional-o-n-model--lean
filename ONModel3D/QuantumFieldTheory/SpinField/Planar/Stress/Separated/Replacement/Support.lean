module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Physical support radii of the allowed lattice readings

Different slots and cubic components may have independent schedules.
A single lattice radius whose physical size vanishes encloses them all.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {a : ℕ → Spacing} {D : Calibration} {p : ℕ → ℕ} {ρ : ℝ}
    {n : ℕ} {s : Fin n → Slot}

private theorem readPart_support (Δ B : ℝ) (z : Spacing → Spacing)
    (ha : Vanishing a) (A : Tensor) (c : Part) {W : Width} (hW : Fits D a W) :
    ∃ r : ℕ → ℕ, Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0) ∧
      ∀ k, DependsOn (readPart Δ B z D (a k) k A c W) (box (r k) : Set Site) := by
  cases W with
  | reference =>
    refine ⟨fun _ => (D.base c).val, ?_, fun k σ τ h => ?_⟩
    · simpa only [zero_mul] using ha.mul_const ((D.base c).val : ℝ)
    · simp only [readPart, Pi.smul_apply, template_dependsOn Δ B z (D.base c) _ h]
  | growing R =>
    refine ⟨fun k => (R k).val, hW.2, fun k σ τ h => ?_⟩
    simp only [readPart, Pi.smul_apply, template_dependsOn Δ B z (R k) _ h]
  | calibrated R =>
    refine ⟨fun k => (R k).val, hW.2, fun k σ τ h => ?_⟩
    simp only [readPart, Pi.smul_apply, template_dependsOn Δ B z (R k) _ h]

theorem reading_support (Δ B : ℝ) (z : Spacing → Spacing) (ha : Vanishing a)
    {s : Slot} (hs : Allowed D a s) :
    ∃ r : ℕ → ℕ, Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0) ∧
      ∀ k, DependsOn (reading Δ B z D (a k) k s) (box (r k) : Set Site) := by
  cases s with
  | spin i =>
    refine ⟨fun _ => 0, by simp, fun k σ τ h => ?_⟩
    have h₀ : (0 : Site) ∈ box 0 := by simp [box]; rfl
    simp only [reading, h 0 h₀]
  | probe c X =>
    obtain ⟨r, hr⟩ := hs.2.2.1
    refine ⟨fun _ => r, ?_, fun k σ τ h => ?_⟩
    · simpa only [zero_mul] using ha.mul_const (r : ℝ)
    · simp only [reading, Pi.smul_apply, hr h]
  | tensor A W =>
    obtain ⟨r, hr, hr'⟩ := readPart_support Δ B z ha A .diagonal (hs.2 .diagonal)
    obtain ⟨t, ht, ht'⟩ := readPart_support Δ B z ha A .shear (hs.2 .shear)
    refine ⟨fun k => r k + t k, ?_, fun k σ τ h => ?_⟩
    · simpa only [Nat.cast_add, mul_add, add_zero] using hr.add ht
    · simp only [reading, readTensor, Pi.add_apply,
        dependsOn_box_mono (Nat.le_add_right _ _) (hr' k) h,
        dependsOn_box_mono (Nat.le_add_left _ _) (ht' k) h]

/-- One common support radius for a finite mixed lattice word. -/
theorem common_reading_support (Δ B : ℝ) (z : Spacing → Spacing) (ha : Vanishing a)
    (hs : ∀ i, Allowed D a (s i)) :
    ∃ r : ℕ → ℕ, Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 0) ∧
      ∀ k i, DependsOn (reading Δ B z D (a k) k (s i)) (box (r k) : Set Site) := by
  choose r hr he using fun i => reading_support Δ B z ha (hs i)
  refine ⟨fun k => ∑ i, r i k, ?_, fun k i => ?_⟩
  · simpa only [Nat.cast_sum, Finset.mul_sum, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hr i)
  exact dependsOn_box_mono
    (Finset.single_le_sum (f := fun i => r i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (he i k)

/-- All slots are supported inside the box used by the prediction
estimate at any fixed positive physical distance. -/
theorem eventually_reading_supported (Δ B : ℝ) (z : Spacing → Spacing)
    (ha : Vanishing a) (hs : ∀ i, Allowed D a (s i)) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∀ᶠ k in atTop, ∀ i,
      DependsOn (reading Δ B z D (a k) k (s i)) (box (p k) : Set Site) := by
  obtain ⟨r, hr, he⟩ := common_reading_support Δ B z ha hs
  filter_upwards [hr.eventually_lt hp hρ] with k hk i
  have hlt := lt_of_mul_lt_mul_left hk (a k).property.le
  exact dependsOn_box_mono (Nat.cast_lt.mp hlt).le (he k i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
