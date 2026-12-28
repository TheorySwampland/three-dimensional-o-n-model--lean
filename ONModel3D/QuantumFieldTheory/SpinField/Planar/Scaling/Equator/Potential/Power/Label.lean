module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Polygon

/-! The measured angular derivative supplies its own sign. The
three losses in the finite motion are all paid at the common
exponent of the transported-angle comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M U : ℝ → ℝ → ℝ → ℝ} {B R p z : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ}
    {P H : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ} {c A D E : ℝ}

theorem Label.secant (h : Label M B μ x y R) (hs : Sector M U B) (hp : 0 < p)
    (hB : B ≤ 1) (hz : Real.exp z < B) (hc : 0 ≤ c)
    (hm : Motion (table M p μ x y) P H G z c A D E) :
    Window.Secant (table M p μ x y) G z c (A + D + Real.pi / 2 * E) := by
  have hz' := Real.exp_le_one_iff.mp (hz.le.trans hB)
  have he := mul_nonneg (half_pos Real.pi_pos).le hm.cutoff
  refine ⟨hz', hc, add_nonneg (add_nonneg hm.cost hm.correction) he, hm.diff, ?_,
    fun t _ _ hq hv hv' => hm.lower hz' t hq hv hv'⟩
  intro t q hq
  have hu := (Real.exp_le_exp.mpr hq).trans_lt hz
  rw [h.angular hs hp hu t (hm.diff t q hq)]
  exact h.nonnegative hs hp hu.le t

variable {b : ℕ → ℝ} {g L : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {W : ℕ → ℝ → ℝ → ℝ}

/-- Both averages and the local transport inequality use exactly the
same physical labels. Local radial integrability suffices at
each finite time. -/
theorem Polygon.transport (h : Polygon (M ∘ b) b B) (hs : Sector M U B) (hp : 0 < p)
    (hz : Real.exp z < B) (hc : 0 ≤ c) (he : Radial.Estimate L X g b B)
    (hv : Variation (M ∘ b) (g ∘ b) W) (hw : ∀ k u v, 0 ≤ W k u v)
    (hM : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2))
    (hx : Measurable x) (hy : Measurable y)
    (hxy : ∀ᵐ r ∂μ, |x r| ≤ R ∧ |y r| ≤ R) (dx : Density μ x) (dy : Density μ y)
    (hm : Motion (table M p μ x y) P H (armTable L X μ x y) z c A D E) :
    LabelAverage (mixture M (law p) ∘ opening z) (Window.table (table M p μ x y) z) μ x y R ∧
    Window.Pulse.Average L X (armTable L X μ x y) μ x y ∧
    Window.Secant (table M p μ x y) (armTable L X μ x y) z c
      (A + D + Real.pi / 2 * E) := by
  have hb := he.aperture
  have ho (k : ℕ) (s : ℝ) : (g ∘ b) 0 s ≤ (g ∘ b) k s :=
    he.order s (hb.valid k) (hb.valid 0) (hb.order (Nat.zero_le _))
  have hl : Label M B μ x y R :=
    ⟨hx, hy, hxy, hM, (h.linear hb).envelope hs hb (h.geometric hb) hv ho hw⟩
  exact ⟨hl.average hp hz.le, hl.arms dx dy he, hl.secant hs hp h.small hz hc hm⟩

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
