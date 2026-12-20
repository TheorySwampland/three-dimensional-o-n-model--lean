module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LocalBall
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc
public import Mathlib.Topology.TietzeExtension

/-! Pass from a normalized disc to a single chord. The new measure is
the image of the radial law, without renormalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Multi

variable {N : ℕ+} {i j : Fin N}

theorem extend_sign {f : Disc i j → ℝ} (hf : Continuous f)
    (hp : 0 < ∫ x, f x ∂discLaw i j) :
    ∃ F : Transverse i j → ℝ, Continuous F ∧ (∀ x : Disc i j, F x.val = f x) ∧
      (0 < ∫ x in Metric.closedBall (0 : Transverse i j) 1, F x) := by
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall
    (show C(Disc i j,ℝ) from ⟨f,hf⟩)
  have he (x : Disc i j) : F x.val = f x := ContinuousMap.congr_fun hF x
  refine ⟨F,F.continuous,he,?_⟩
  rw [discLaw,integral_smul_measure,smul_eq_mul] at hp
  have ht := pos_of_mul_pos_right hp ENNReal.toReal_nonneg
  rw [← integral_subtype measurableSet_closedBall (⇑F)]
  simp only [he]
  exact ht

theorem localize_disc [Nontrivial (Transverse i j)] {f g : Disc i j → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 0 < ∫ x, f x ∂discLaw i j)
    (hq : 0 < ∫ x, g x ∂discLaw i j) :
    ∃ (c : Chord (Transverse i j)) (w : Profile),
      (0 < ∫ u, f (c.point u) ∂lineLaw w) ∧ (0 < ∫ u, g (c.point u) ∂lineLaw w) := by
  obtain ⟨F,hF,he,hF'⟩ := extend_sign hf hp
  obtain ⟨G,hG,hj,hG'⟩ := extend_sign hg hq
  obtain ⟨c,w,h₁,h₂⟩ := localize_ball hF hG hF' hG'
  refine ⟨c,w,?_,?_⟩
  · simp only [← he]
    exact h₁
  · simp only [← hj]
    exact h₂

def mappedLine (c : Chord (Transverse i j)) (w : Profile) : Measure (Disc i j) :=
  (lineLaw w).map c.point

instance (c : Chord (Transverse i j)) (w : Profile) : IsFiniteMeasure (mappedLine c w) :=
  by unfold mappedLine; infer_instance

theorem map_line_sign [Nontrivial (Transverse i j)] {f g : Disc i j → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hp : 0 < ∫ x, f x ∂discLaw i j)
    (hq : 0 < ∫ x, g x ∂discLaw i j) :
    ∃ (c : Chord (Transverse i j)) (w : Profile),
      (0 < ∫ x, f x ∂mappedLine c w) ∧ (0 < ∫ x, g x ∂mappedLine c w) := by
  obtain ⟨c,w,h₁,h₂⟩ := localize_disc hf hg hp hq
  refine ⟨c,w,?_,?_⟩
  · rwa [mappedLine,integral_map c.continuous_point.measurable.aemeasurable hf.aestronglyMeasurable]
  · rwa [mappedLine,integral_map c.continuous_point.measurable.aemeasurable hg.aestronglyMeasurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
