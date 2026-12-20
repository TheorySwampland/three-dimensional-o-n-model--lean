module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceJoin
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Window

/-! A segment chosen from the unoriented data gives an injection into
the two signed dipole sectors. Their masses are equal by symmetry of
the spin inner product. No connection through the exterior is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped InnerProductSpace

variable {Λ T : Finset Site} {β : ℝ} {x y : ↥Λ}

private theorem signed_dipole_sum (hβ : 0 ≤ β) (h : T ⊆ Λ) (x y : ↥Λ) :
    HasSum (fun p => decoratedMass β Λ T h (dipole x y) (dipole x y) p +
        decoratedMass β Λ T h (dipole y x) (dipole y x) p)
      (2 * ((∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
        (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure))) := by
  have he (μ : Measure (SpinConfiguration 2)) :
      (∫ σ, ⟪(σ y.val).val,(σ x.val).val⟫_ℝ ∂μ) =
        ∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
  have ht := hasSum_decoratedMass_dipole hβ h y x
  rw [he,he] at ht
  rw [two_mul]
  exact (hasSum_decoratedMass_dipole hβ h x y).add ht

theorem decoratedLaw_le_dipole (hβ : 0 ≤ β) (h : T ⊆ Λ) (hxy : x ≠ y)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T)
    (s : Set (Decorated Λ T)) (M : MaskRule Λ T)
    (hM : ∀ u w, (u,w) ∈ s → BoxFits h u w → JoinMask h x y u w (M (fun e => (u e).1) w)) :
    (decoratedLaw hβ Λ T h).toMeasure.real s ≤
      2 * ((∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
        (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure)) := by
  let μ := (decoratedLaw hβ Λ T h).toMeasure
  have hs : HasSum (s.indicator fun p => μ.real {p}) (μ.real s) :=
    ((hasSum_real_atom μ).summable.indicator s).hasSum_iff.mpr (real_eq_tsum μ s).symm
  have hn (p : Decorated Λ T) : 0 ≤ decoratedMass β Λ T h (dipole x y) (dipole x y) p +
      decoratedMass β Λ T h (dipole y x) (dipole y x) p :=
    add_nonneg (decoratedMass_nonneg hβ h _ _ _) (decoratedMass_nonneg hβ h _ _ _)
  refine hasSum_le_inj (switchDecorated M) (switchDecorated_involutive M).injective
    (fun p _ => hn p) ?_ hs (signed_dipole_sum hβ h x y)
  rintro ⟨u,w⟩
  by_cases hp : (u,w) ∈ s
  · rw [Set.indicator_of_mem hp]
    by_cases hz : μ {(u,w)} = 0
    · rw [measureReal_def,hz,ENNReal.toReal_zero]
      exact hn _
    obtain ⟨hu,hw⟩ := ae_iff_of_countable.mp (decoratedLaw_support hβ h) (u,w) hz
    rw [show μ = (decoratedLaw hβ Λ T h).toMeasure from rfl,decoratedLaw_singleton]
    rcases (hM u w hp hw).mass_or β hxy hall hu hw with he | he
    · exact he.le.trans (le_add_of_nonneg_right (decoratedMass_nonneg hβ h _ _ _))
    · exact he.le.trans (le_add_of_nonneg_left (decoratedMass_nonneg hβ h _ _ _))
  · rw [Set.indicator_of_notMem hp]
    exact hn _

theorem decoratedLaw_le_free (hβ : 0 ≤ β) (h : T ⊆ Λ) (hxy : x ≠ y)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T)
    (s : Set (Decorated Λ T)) (M : MaskRule Λ T)
    (hM : ∀ u w, (u,w) ∈ s → BoxFits h u w → JoinMask h x y u w (M (fun e => (u e).1) w)) :
    (decoratedLaw hβ Λ T h).toMeasure.real s ≤
      2 * (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure) := by
  refine (decoratedLaw_le_dipole hβ h hxy hall s M hM).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ?_ ?_) zero_le_two)
  · exact hasSum_le (divergenceMass_nonneg .blue hβ _) hasSum_zero
      (hasSum_divergenceMass_dipole .blue β x y)
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
    filter_upwards with σ
    simpa only [norm_eq_of_mem_sphere,one_mul] using
      norm_inner_le_norm (𝕜 := ℝ) (σ x.val).val (σ y.val).val

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
