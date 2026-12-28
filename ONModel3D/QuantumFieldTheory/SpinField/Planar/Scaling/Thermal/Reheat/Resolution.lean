module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel

/-! The channel can be specified by the spectrum of the canonical
component kernel. Only pointwise positivity of a leading coefficient
is required. The expansion at the first separation and compactness
give its uniform upper bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory
open Infrared (Dipole Radial ComparisonAtScale covariance)
open scoped Topology

variable {S : LatticeFamily} {P Y : FieldLaw 2} {G : ℝ → ℝ} {η α D : ℝ}
    {L : ℕ → Infrared.Row} {H A : Dipole}

/-- The fourth-order resolution and the leading dipole coefficient
belong to the very same law and the same energy. -/
def ResolutionTests (S : LatticeFamily) (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ) : Prop :=
  ContinuousOn axisDimension (Infrared.cluster P (profile P)) →
  (∃ ε > (0 : ℝ), ∀ Y ∈ Infrared.cluster P (profile P), Y ∈ family S ∧
    Scales Y (axisDimension Y) ∧ 1/2 + ε ≤ axisDimension Y ∧ axisDimension Y + ε ≤ 3/4 ∧
    Strict (profile Y) η ∧ Conformal (componentKernel Y) (axisDimension Y)) →
  ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ D : ℝ),
    Geometry H A ∧ LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
    0 < α ∧ 0 < γ ∧ 0 < D ∧

    (∀ Y ∈ Infrared.cluster P (profile P),
      (∃ μ : Crossing.Spectrum, Crossing.Resolution (componentKernel Y 4) (axisDimension Y) μ ∧
        Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, E Y ≤ x.1) ∧
      ∃ p > (0 : ℝ), Radial Y H A (axisDimension Y) (E Y) α p 1 D) ∧
    ComparisonAtScale L P (profile P) E H ∧
    Infrared.Reconstruction L P (profile P) E H A γ

private theorem first_bound (ho : Orbit P G η) {e p Δ B : ℝ}
    (hY : Y ∈ Infrared.cluster P G) (hs : Scales Y Δ)
    (hr : Radial Y H A Δ e α p 1 D) (hb : covariance Y (profile Y) H A 1 1 ≤ B) :
    p ≤ B + D := by
  have he := hr.error 0
  have h₁ := ho.power hY hs _ one_pos
  simp only [pow_zero, Real.one_rpow, one_mul, mul_one] at he h₁
  unfold covariance at he hb
  simp only [h₁, Real.one_rpow] at he hb
  linarith only [(abs_le.mp he).1, hb]

private theorem enlarge {e p Δ B : ℝ} (h : Radial Y H A Δ e α p 1 D)
    (hb : D ≤ B) : Radial Y H A Δ e α p 1 B := by
  obtain ⟨μ, f, hf, hd, hm, he⟩ := h
  exact ⟨μ, f, hf, hd.trans hb, hm, he⟩

theorem ResolutionTests.channelTests (hr : ResolutionTests S L P η) (hS : IsRawField S)
    (ho : Orbit P (profile P) η) (hm : Infrared.cluster P (profile P) ⊆ family S)
    (hi : ∀ Y ∈ Infrared.cluster P (profile P), Scales Y (axisDimension Y) →
      Conformal (componentKernel Y) (axisDimension Y)) :
    ChannelTests L P η := by
  intro hc hs
  obtain ⟨ε, hε, hs⟩ := hs
  have hscale (Y) (hY : Y ∈ Infrared.cluster P (profile P)) := (hs Y hY).2.2.1
  obtain ⟨H, A, E, α, γ, D, hw, hE, hα, hγ, hD, ha, hcmp, hrec⟩ :=
    hr hc ⟨ε, hε, fun Y hY => ⟨hm hY, hscale Y hY, (hs Y hY).2.2.2.1,
      (hs Y hY).2.2.2.2, (hs Y hY).2.1, hi Y hY (hscale Y hY)⟩⟩
  have hx := ho.extracts fun Y hY => ⟨_, hscale Y hY⟩
  obtain ⟨B, hb⟩ := ho.isCompact.bddAbove_image
    (ho.continuousOn_covariance hx H A one_pos one_pos)
  let K := max 1 (max D (B + D))
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨H, A, E, α, γ, K, hw, hE, hα, hγ, zero_lt_one.trans_le hK, ?_, hcmp, hrec⟩
  intro Y hY
  obtain ⟨⟨μ, hμ, hspin, he⟩, p, hp, hv⟩ := ha Y hY
  obtain ⟨_, _, _, h⟩ := hm hY
  have hu : p ≤ B + D := first_bound ho hY (hscale Y hY) hv (hb ⟨Y, hY, rfl⟩)
  exact ⟨h.channel hS (hi Y hY (hscale Y hY)) hμ hspin he, p, 1, hp,
    hu.trans ((le_max_right ..).trans (le_max_right ..)), one_pos, hK,
    enlarge hv ((le_max_left ..).trans (le_max_right ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
