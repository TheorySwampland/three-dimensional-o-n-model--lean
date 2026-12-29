module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Attainable

/-! Projection transport at continuity parameters. Discrete boundary
conventions may vary with the scale. Only strictly interior and
strictly exterior comparisons are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter Set Submodule TopologicalSpace
open UniqueCFT.Entropy.Kosaki (GermLimit GermLocality GermRecovery)
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : ℝ → Submodule ℝ E} [∀ t, (P t).HasOrthogonalProjection]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {D : Set E} {t : ℝ}

theorem from_below (hc : ∀ x : E, ContinuousAt (fun s => (P s).starProjection x) t)
    (hl : ∀ s < t, GermRecovery J (P s) Q) :
    GermRecovery J (P t) Q := by
  apply recovery.mpr
  intro x hx
  have ht : Tendsto (fun s => (P s).starProjection x) (𝓝[<] t) (𝓝 x) := by
    have he := (hc x).continuousWithinAt (s := Iio t)
    simpa only [ContinuousWithinAt,starProjection_eq_self_iff.mpr hx] using he
  refine (attainable_closed J Q).mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact recovery.mp (hl s hs) ((P s).starProjection_apply_mem x)

theorem from_above (hc : ∀ x : E, ContinuousAt (fun s => (P s).starProjection x) t)
    (hu : ∀ s > t, GermLocality J (P s) Q D) :
    GermLocality J (P t) Q D := by
  intro x hx k hk y hw
  apply starProjection_eq_self_iff.mp
  have ht : Tendsto (fun s => (P s).starProjection y) (𝓝[>] t)
      (𝓝 ((P t).starProjection y)) := (hc y).continuousWithinAt
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (starProjection_eq_self_iff.mpr (hu s hs x hx k hk y hw)).symm

variable [SeparableSpace E] [CompleteSpace E] [CompleteSpace H]

theorem sandwich (hd : Dense D) (hc : ∀ x : E,
    ContinuousAt (fun s => (P s).starProjection x) t)
    (hl : ∀ s < t, GermRecovery J (P s) Q)
    (hu : ∀ s > t, GermLocality J (P s) Q D) :
    GermLimit J (P t) Q :=
  GermLimit.of_bounds hd (from_below hc hl) (from_above hc hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
