module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor

/-! # Positive weak insertions by deletion of one coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

private theorem step {A B C a u d X Y : ℝ} (h₀ : 0 ≤ B) (hB : B ≤ C * A)
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hx : X ≤ a * A) (hy : Y ≤ (a+d) * B) :
    X + u * Y ≤ (a + C*u*d) * (A + u*B) := by
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hy hu)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hB (mul_nonneg hu hd)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hC hu) hd) (mul_nonneg hu h₀)
  linarith only [h₁, h₂]

variable [IsFiniteMeasure ν]

/-- Contribution of a candidate site in the presence of both fixed pins
and weak insertions. A weakly inserted point `j` costs at most `C*p j`
times the increment from pinning it. -/
theorem Bounds.insert_weak (h : Bounds ν H Hπ C) (hp : ∀ j ∈ V, 0 ≤ p j)
    (hd : Disjoint J V) {i : Site} (hi : i ∉ J) (hi' : i ∉ V) :
    (∫ ω, H i ω * factor H J V p ω ∂ν) ≤
      (1 + C * ∑ j ∈ J, (1 + ‖i-j‖)⁻¹ +
        C^2 * ∑ j ∈ V, p j * (1 + ‖i-j‖)⁻¹) * ∫ ω, factor H J V p ω ∂ν := by
  induction V using Finset.induction_on generalizing J with
  | empty => simpa [factor] using h.insert_le i J hi
  | @insert j V hj ih =>
    have hij : i ≠ j := fun e => hi' (Finset.mem_insert.mpr (.inl e))
    have hiV : i ∉ V := fun h => hi' (Finset.mem_insert_of_mem h)
    obtain ⟨hjJ, hd⟩ := Finset.disjoint_insert_right.mp hd
    have hu := hp j (Finset.mem_insert_self _ _)
    have hp' (k : Site) (hk : k ∈ V) := hp k (Finset.mem_insert_of_mem hk)
    have hx := ih hp' hd hi hiV
    have hy := ih hp' (Finset.disjoint_insert_left.mpr ⟨hj, hd⟩)
      (by simp [hij, hi]) hiV
    let a := 1 + C * ∑ k ∈ J, (1 + ‖i-k‖)⁻¹ +
      C^2 * ∑ k ∈ V, p k * (1 + ‖i-k‖)⁻¹
    let d := C * (1 + ‖i-j‖)⁻¹
    have h₀ : 0 ≤ ∫ ω, factor H (insert j J) V p ω ∂ν :=
      integral_nonneg (h.factor_nonneg (insert j J) hp')
    have hB : (∫ ω, factor H (insert j J) V p ω ∂ν) ≤
        C * ∫ ω, factor H J V p ω ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono ((h.factor_bounded _ _ _).integrable _)
        (((h.factor_bounded _ _ _).const_mul C).integrable _) fun ω => ?_
      rw [factor_hard hjJ]
      exact mul_le_mul_of_nonneg_right (h.bound j ω).2 (h.factor_nonneg J hp' ω)
    have hd₀ : 0 ≤ d := mul_nonneg h.nonneg (by positivity)
    rw [Finset.sum_insert hjJ, show 1 + C * ((1 + ‖i-j‖)⁻¹ +
      ∑ k ∈ J, (1 + ‖i-k‖)⁻¹) + C^2 * ∑ k ∈ V, p k * (1 + ‖i-k‖)⁻¹ = a + d by
        unfold a d; ring] at hy
    rw [h.insert_factor hj hjJ p (h.bounded i), h.insert_mean hj hjJ p,
      Finset.sum_insert hj, show 1 + C * ∑ k ∈ J, (1 + ‖i-k‖)⁻¹ +
        C^2 * (p j * (1 + ‖i-j‖)⁻¹ + ∑ k ∈ V, p k * (1 + ‖i-k‖)⁻¹) = a + C*p j*d by
          unfold a d; ring]
    exact step h₀ hB h.nonneg hu hd₀ hx hy


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
