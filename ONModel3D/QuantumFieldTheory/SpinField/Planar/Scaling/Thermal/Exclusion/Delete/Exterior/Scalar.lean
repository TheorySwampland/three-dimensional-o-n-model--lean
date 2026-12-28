module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Density

/-! The distant-source expectation in the exterior of a cut. Use the
normalized density as the central observable at twice the limiting
radius. Its first prediction is bounded independently of the cut
radius and of the observation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
variable {P : ℝ × κ × ι → Wall.Pair}

theorem Decay.scalar (h : Decay l m N V d C L) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hy : Represents l m V d P) :
    ∃ A > (0 : ℝ), ∀ (r : ℕ → ℕ) (s : ℝ), 0 < s →
      Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ z in limits l m, (∫ σ, density (r (N z.2.2)) σ * (P z).Y σ ∂vacuum) ≤ A * s ^ d := by
  obtain ⟨D,hD,hp⟩ := prediction_bound ht
  have hc := h.positive
  refine ⟨D * (C + 1) * 2 ^ d,by positivity,?_⟩
  intro r s hs hr
  let X (j : ι) : Observable := density (r (N j))
  have hx : ∀ᶠ j in l, IsBoundedObservable (X j) ∧
      DependsOn (X j) (box ⌊2 * s * N j⌋₊ : Set Site) ∧
      prediction (X j) ⌊2 * s * N j⌋₊ ≤ D := by
    filter_upwards [hn.eventually (outside hs hr)] with j hj
    exact ⟨.of_continuous (density _).continuous,cut_depends hj,hp hj⟩
  have he := h.estimate (by positivity : 0 < 2 * s) hy hD hx
  filter_upwards [he] with z hz
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le,← mul_assoc] at hz
  exact (le_abs_self (test X P z)).trans hz

/-- Compact placement of the unscaled point field away from the
origin suffices for the exterior support of the normalized source.
The support condition uses a separate lattice cutoff for each point. -/
theorem Represents.far (hy : Represents l m V d P)
    (hV : ∀ y : ℝ, 0 < y → ∀ᶠ z in m.curry l,
      DependsOn (V y z.1 z.2) {x : Site | y / 2 * N z.2 ≤ ‖x‖}) :
    ∀ s : ℝ, 0 < s → ∀ᶠ z in limits l m,
      DependsOn (P z).Y {x : Site | s * N z.2.2 ≤ ‖x‖} := by
  intro s hs
  have hu : ∀ᶠ z in limits l m, DependsOn (V z.1 z.2.1 z.2.2)
      {x : Site | s * N z.2.2 ≤ ‖x‖} := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_ge_atTop (2 * s)] with y h
    filter_upwards [hV y (by linarith)] with z hz
    refine hz.mono ?_
    intro x hx
    exact (mul_le_mul_of_nonneg_right (by linarith : s ≤ y / 2)
      (Nat.cast_nonneg _)).trans hx
  filter_upwards [hu,hy] with z hz he σ τ hστ
  rw [he,he,hz hστ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
