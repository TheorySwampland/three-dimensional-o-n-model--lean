module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Contact
import Mathlib.Tactic.Positivity

/-! The gradient along the straight transport segment of velocity.md,
including the weighted Hessian bounds at contact. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Transport MeasureTheory Set

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
  {φ ψ : (ι → ℝ) → ℝ} {c : ℝ → ℝ} {H s : ℝ}

/-- The construction requires only a nonempty set on which the dual inequality holds. -/
theorem exists_gradient_of_nonempty (hne : K.Nonempty) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hslope : ∀ x, |deriv c x| ≤ H)
    (hs : s ∈ Ioo 0 1) (hdual : Dual K (cost c) π φ ψ) :
    ∃ (f : E → ℝ) (g : E → E),
      (∀ w, HasFDerivAt f (dotProductCLM (g w)) w) ∧
      (∃ L, LipschitzWith L g) ∧
      (∀ w i, |g w i| ≤ H) ∧
      (∀ x ∈ K, ∀ y ∈ K, φ x + ψ y = cost c (x, y) → g (point s (x, y)) = speed c (x, y)) ∧
      (∀ w (D : E →L[ℝ] E), HasFDerivAt g D w →
        (∀ a b, dotProduct (D a) b = dotProduct (D b) a) ∧
        ∀ a, -s⁻¹ * dotProduct a a ≤ dotProduct (D a) a ∧
          dotProduct (D a) a ≤ (1 - s)⁻¹ * dotProduct a a) ∧
      (∀ x ∈ K, ∀ y ∈ K, φ x + ψ y = cost c (x, y) →
        ∀ D : E →L[ℝ] E, HasFDerivAt g D (point s (x, y)) → ∀ a,
          -s⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2) ≤ dotProduct (D a) a ∧
          dotProduct (D a) a ≤ (1 - s)⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, g, he⟩ := exists_envelope (K := K) ⟨x₀, hx₀⟩ fun w =>
    ⟨_, lower_minorant hc hbound hs hdual hx₀ w⟩
  have hA : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.1.le
  have hB : 0 ≤ (1 - s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hs.2.le)
  have h2 : ∀ y ∈ K, ∀ z v, upper c ψ s y (z + v) + upper c ψ s y (z - v) ≤
      2 * upper c ψ s y z + (1 - s)⁻¹ * dotProduct v v :=
    fun y _ => upper_second hc hbound hs ψ y
  have hr := he.remainder hA hB h2
  have hf := hasFDerivAt_of_remainder hr
  exact ⟨f, g, hf, lipschitz_of_remainder hr (by positivity),
    he.coordinate (fun y _ => upper_increment hc hslope hs ψ y),
    fun _ hx _ hy hxy => (envelope_contact hc hbound hs hdual he hx hy hxy).2.2,
    fun _ _ hD => ⟨hessian_symmetric hf hD, he.hessian h2 hf hD⟩,
    fun _ hx _ hy hxy _ hD => contact_hessian hc hbound hs hdual he hf hx hy hxy hD⟩

/-- A globally Lipschitz gradient extending the velocity on the contact set.
The sharper curvature bounds on this set use the Hessian of the cost. -/
theorem exists_gradient (_hK : IsCompact K) (hne : K.Nonempty) (hc : Smooth c)
    (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hslope : ∀ x, |deriv c x| ≤ H)
    (hs : s ∈ Ioo 0 1) (hdual : Dual K (cost c) π φ ψ) :
    ∃ (f : E → ℝ) (g : E → E),
      (∀ w, HasFDerivAt f (dotProductCLM (g w)) w) ∧
      (∃ L, LipschitzWith L g) ∧
      (∀ w i, |g w i| ≤ H) ∧
      (∀ x ∈ K, ∀ y ∈ K, φ x + ψ y = cost c (x, y) → g (point s (x, y)) = speed c (x, y)) ∧
      (∀ w (D : E →L[ℝ] E), HasFDerivAt g D w →
        (∀ a b, dotProduct (D a) b = dotProduct (D b) a) ∧
        ∀ a, -s⁻¹ * dotProduct a a ≤ dotProduct (D a) a ∧
          dotProduct (D a) a ≤ (1 - s)⁻¹ * dotProduct a a) ∧
      (∀ x ∈ K, ∀ y ∈ K, φ x + ψ y = cost c (x, y) →
        ∀ D : E →L[ℝ] E, HasFDerivAt g D (point s (x, y)) → ∀ a,
          -s⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2) ≤ dotProduct (D a) a ∧
          dotProduct (D a) a ≤ (1 - s)⁻¹ * (∑ i, weight c (x, y) i * (a i) ^ 2)) :=
  exists_gradient_of_nonempty hne hc hbound hslope hs hdual

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
