module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smooth.Derivative

/-! Start with arbitrary bounded labels and a compact time test.
The smoothed labels and the joint derivative are supplied by the
polygon comparison at finite lattice scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M U : ℝ → ℝ → ℝ → ℝ}
  {B R p z : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ} {φ : ℝ → ℝ}
  {b : ℕ → ℝ} {g L : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {W : ℕ → ℝ → ℝ → ℝ}

/-- The first conclusion supplies the differentiability field of
the corrected motion. The other conclusions give the marginals
and the support required for both averages. -/
theorem Polygon.regularity (h : Polygon (M ∘ b) b B) (hs : Sector M U B) (hp : 0 < p)
    (hz : Real.exp z < B) (he : Radial.Estimate L X g b B)
    (hv : Variation (M ∘ b) (g ∘ b) W) (hw : ∀ k u v, 0 ≤ W k u v)
    (hM : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2))
    (hx : Measurable x) (hy : Measurable y) (hxy : ∀ᵐ r ∂μ, |x r| ≤ R ∧ |y r| ≤ R)
    (ht : Time φ) (hd : ContDiff ℝ 1 φ) :
    (∀ t q : ℝ, q ≤ z →
      DifferentiableAt ℝ (table M p (μ.prod (distribution φ)) (shift x) (shift y)) (t, q)) ∧
    Density (μ.prod (distribution φ)) (shift x) ∧ Density (μ.prod (distribution φ)) (shift y) ∧
    ∃ D : ℝ, ∀ᵐ w ∂μ.prod (distribution φ), |shift x w| ≤ D ∧ |shift y w| ≤ D := by
  let _ := ht.probability
  have hb := he.aperture
  have ho (k : ℕ) (s : ℝ) : (g ∘ b) 0 s ≤ (g ∘ b) k s :=
    he.order s (hb.valid k) (hb.valid 0) (hb.order (Nat.zero_le _))
  have hl : Label M B μ x y R :=
    ⟨hx, hy, hxy, hM, (h.linear hb).envelope hs hb (h.geometric hb) hv ho hw⟩
  obtain ⟨C, hc, hc'⟩ := ht.bounded
  obtain ⟨A, _, ha⟩ := ht.support
  refine ⟨fun t q hq => ?_, density_shift hc hc' hx, density_shift hc hc' hy,
    ⟨A + R, shift_support hxy ha⟩⟩
  exact (hl.differentiated hs ht hd hp (w := (t, q))
    ((Real.exp_le_exp.mpr hq).trans_lt hz)).2.differentiableAt

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
