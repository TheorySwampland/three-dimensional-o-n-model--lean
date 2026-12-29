module

public import UniqueCFT.Entropy.Planar.Space

/-! Bounded complex functions act on ambient L² by multiplication.
The adjoint multiplies by the conjugate function. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [m : MeasurableSpace X] (μ : Measure X)

private def fullRecord : UniqueCFT.Entropy.Planar.Space m μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearEquiv :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, mem_lpMeas_iff_aestronglyMeasurable.mpr (Lp.aestronglyMeasurable x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' := fun _ => rfl

variable (f : X → ℂ)

private theorem essential_bound (hb : ∃ K : ℝ, ∀ ω, ‖f ω‖ ≤ K) :
    ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖f ω‖ ≤ K := by
  obtain ⟨K, hK⟩ := hb
  exact ⟨K, Filter.Eventually.of_forall hK⟩

variable (hf : Measurable f) (hb : ∃ K : ℝ, ∀ ω, ‖f ω‖ ≤ K)

/-- Multiplication by a bounded measurable function on complex L². -/
def multiplier : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  letI : Fact (m ≤ m) := ⟨le_rfl⟩
  let e := (fullRecord μ).toContinuousLinearEquiv
  e.toContinuousLinearMap.comp
    ((UniqueCFT.Entropy.Planar.mul m μ f hf.aestronglyMeasurable
      (essential_bound μ f hb)).comp e.symm.toContinuousLinearMap)

theorem multiplier_ae (x : Lp ℂ 2 μ) :
    ⇑(multiplier μ f hf hb x) =ᵐ[μ] fun ω => f ω * x ω := by
  let _ : Fact (m ≤ m) := ⟨le_rfl⟩
  exact UniqueCFT.Entropy.Planar.mul_ae m μ f hf.aestronglyMeasurable
    (essential_bound μ f hb) ((fullRecord μ).symm x)

theorem multiplier_adjoint :
    (multiplier μ f hf hb).adjoint =
      multiplier μ (fun ω => star (f ω)) (continuous_star.measurable.comp hf)
        (by obtain ⟨K, hK⟩ := hb; exact ⟨K, fun ω => (norm_star _).trans_le (hK ω)⟩) := by
  have hs : ∃ K : ℝ, ∀ ω, ‖star (f ω)‖ ≤ K := by
    simpa only [norm_star] using hb
  have hsf : Measurable (fun ω => star (f ω)) := continuous_star.measurable.comp hf
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae μ _ hsf hs x, multiplier_ae μ f hf hb y] with ω hx hy
  rw [hx, hy]
  change ⟪star (f ω) • x ω, y ω⟫_ℂ = ⟪x ω, f ω • y ω⟫_ℂ
  simp
  ac_rfl

theorem multiplier_mul (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∃ K : ℝ, ∀ ω, ‖f ω‖ ≤ K) (hc : ∃ K : ℝ, ∀ ω, ‖g ω‖ ≤ K) :
    multiplier μ f hf hb * multiplier μ g hg hc =
      multiplier μ (fun ω => f ω * g ω) (hf.mul hg)
        (by
          obtain ⟨K, hK⟩ := hb
          obtain ⟨L, hL⟩ := hc
          refine ⟨K * L, fun ω => ?_⟩
          rw [norm_mul]
          exact mul_le_mul (hK ω) (hL ω) (norm_nonneg _) ((norm_nonneg _).trans (hK ω))) := by
  have hfg : ∃ K : ℝ, ∀ ω, ‖f ω * g ω‖ ≤ K := by
    obtain ⟨K, hK⟩ := hb
    obtain ⟨L, hL⟩ := hc
    refine ⟨K * L, fun ω => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hK ω) (hL ω) (norm_nonneg _) ((norm_nonneg _).trans (hK ω))
  ext1 x
  apply Lp.ext
  change ⇑(multiplier μ f hf hb (multiplier μ g hg hc x)) =ᵐ[μ]
    ⇑(multiplier μ (fun ω => f ω * g ω) (hf.mul hg) hfg x)
  filter_upwards [multiplier_ae μ f hf hb (multiplier μ g hg hc x), multiplier_ae μ g hg hc x,
    multiplier_ae μ (fun ω => f ω * g ω) (hf.mul hg) hfg x] with ω hx hy hxy
  rw [hx, hy, hxy, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
