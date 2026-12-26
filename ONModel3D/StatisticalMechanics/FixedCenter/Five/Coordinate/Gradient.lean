module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Tangent
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Orientation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Recovery
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Contact
import Mathlib.Tactic

/-! The same transport potential supplies global chord bounds, needed for
injectivity at arbitrary points of the replica charts. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open MeasureTheory Set Transport Linear

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ} {s H : ℝ}
  {π : Measure ((ι → ℝ) × (ι → ℝ))} {φ ψ : (ι → ℝ) → ℝ}
  {g : (ι → ℝ) → ι → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

structure Gradient (π : Measure P) (c : ℝ → ℝ) (s H : ℝ) (g : E → E) : Prop
    extends ExtendsSpeed π c s g where
  bounded : ∀ x i, |g x i| ≤ H
  upper : UpperField g (1 - s)⁻¹
  lower : UpperField (-g) s⁻¹

theorem exists_gradient (hne : K.Nonempty) (hK : π.support ⊆ K ×ˢ K)
    (hc : Smooth c) (hbound : ∀ x, deriv (deriv c) x ≤ 1) (hslope : ∀ x, |deriv c x| ≤ H)
    (hs : s ∈ Ioo 0 1) (hdual : Dual K (cost c) π φ ψ) :
    ∃ g, Gradient π c s H g := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, g, he⟩ := Potential.exists_envelope (K := K) ⟨x₀, hx₀⟩ fun w =>
    ⟨_, Potential.lower_minorant hc hbound hs hdual hx₀ w⟩
  have hA : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.1.le
  have hB : 0 ≤ (1 - s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hs.2.le)
  have hu : ∀ y ∈ K, ∀ z v, Potential.upper c ψ s y (z + v) + Potential.upper c ψ s y (z - v) ≤
      2 * Potential.upper c ψ s y z + (1 - s)⁻¹ * (v ⬝ᵥ v) :=
    fun y _ => Potential.upper_second hc hbound hs ψ y
  have hr := he.remainder hA hB hu
  have hf := Potential.hasFDerivAt_of_remainder hr
  refine ⟨g, ⟨Potential.lipschitz_of_remainder hr (by positivity), ?_⟩,
    he.coordinate (fun y _ => Potential.upper_increment hc hslope hs ψ y),
    upperField_of_tangent (tangent_upper hf (he.second hu)), envelope_lower_field he⟩
  intro z hz
  exact (Potential.envelope_contact hc hbound hs hdual he (hK hz).1 (hK hz).2
    (hdual.eq_of_mem_support hc hz)).2.2

theorem Gradient.fieldBound (hg : Gradient π c s H g)
    {w d e : ι → ℝ → ℝ} {C : ℝ} (h : Chart w d e C) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hH : 0 ≤ H) : FieldBound (velocity w d g) s (2 * C * H) :=
  h.fieldBound hs hg.upper hg.lower hg.bounded hH

theorem Gradient.lipschitz_velocity (hg : Gradient π c s H g)
    {w d e : ι → ℝ → ℝ} {C : ℝ} (h : Chart w d e C) (hH : 0 ≤ H) :
    ∃ B, LipschitzWith B (velocity w d g) := by
  obtain ⟨B, hB⟩ := hg.lipschitz
  exact ⟨_, h.lipschitz_velocity hB hH hg.bounded⟩

theorem jacobian_eq_jac [DecidableEq ι] (g : E → E) (x : E) :
    jacobian g x = jac g x := by
  ext i j
  rw [jacobian, LinearMap.toMatrix'_apply, jac_apply]
  rfl

theorem measurable_jacobian [DecidableEq ι] (g : E → E) : Measurable (jacobian g) := by
  simpa only [funext (jacobian_eq_jac g)] using measurable_jac g

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
