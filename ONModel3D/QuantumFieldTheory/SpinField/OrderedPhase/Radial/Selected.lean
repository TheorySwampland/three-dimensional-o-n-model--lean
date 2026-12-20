module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Dot

/-! Selected axial states inherit the finite angular comparisons of
embedding/association/longitudinal.md, lines 33–38. A fixed neighboring
bond can be tilted before passage to the limit as in continuity/small.md,
lines 68–75. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation (fieldLaw quotient)

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

private theorem continuous_site_axis (i : Fin N) (a : Site) :
    Continuous (fun σ : SpinConfiguration N => (σ a).val i) :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply a))

theorem Split.covariance_nonneg (D : Split A i j) (hν : Face.IsMaximal β i ν)
    (hβ : 0 < β) {H : SpinConfiguration N → ℝ} (hH : Continuous H) (a : Site)
    (hp : ∀ {V : Type} [AddCommGroup V] [Fintype V] (π : Site →+ V) (p : ℝ)
      (hp : 0 ≤ p) (c : ℝ),
      Density D (torusGraph π hβ.le hp le_rfl) (fieldLaw β π i p).toMeasure 1 c →
      Positive (fieldLaw β π i p).toMeasure 1 (fun η => H (η ∘ π))
        (fun η => (η (π a)).val i)) :
    0 ≤ covariance H (fun σ => (σ a).val i) ν.toMeasure := by
  refine Positive.cov_nonneg ?_ hH (continuous_site_axis i a)
  refine Positive.of_periodic hν hβ continuous_one hH (continuous_site_axis i a)
    (Eventually.of_forall fun m => ?_)
  have hm : 0 ≤ 1/(m : ℝ) := by positivity
  obtain ⟨c, h⟩ := field_density D (quotient (m^2)) hβ.le hm
  exact hp _ _ hm c h

theorem Split.spin_nonneg (D : Split A i j) (hν : Face.IsMaximal β i ν)
    (hβ : 0 < β) (x y : Site) :
    0 ≤ covariance (fun σ => (σ x).val i) (fun σ => (σ y).val i) ν.toMeasure := by
  refine D.covariance_nonneg hν hβ (continuous_site_axis i x) y ?_
  intro V _ _ π p hp c h
  exact h.spin (π x) (π y)

theorem Split.dot_nonneg (D : Split A i j) (hν : Face.IsMaximal β i ν)
    (hβ : 0 < β) (x y a : Site) :
    0 ≤ covariance (dot A x y) (fun σ => (σ a).val i) ν.toMeasure := by
  refine D.covariance_nonneg hν hβ (continuous_dot A x y) a ?_
  intro V _ _ π p hp c h
  exact h.edge (π x) (π y) (π a)

theorem Split.tilt (D : Split A i j) (hν : Face.IsMaximal β i ν)
    (hβ : 0 < β) (x y z a : Site) (hyz : Neighbors y z) (δ : ℝ) (hδ : |δ| < β/2) :
    Positive ν.toMeasure (fun σ => Real.exp (δ * dot A y z σ)) (dot A x y)
      (fun σ => (σ a).val i) := by
  refine Positive.of_periodic hν hβ ((continuous_dot A y z).const_mul δ).rexp
    (continuous_dot A x y) (continuous_site_axis i a) (Eventually.of_forall fun m => ?_)
  obtain ⟨S, c, h⟩ := neighbor_density D (quotient (m^2)) hβ.le
    (show 0 ≤ 1/(m : ℝ) by positivity) hyz hδ
  exact h.edge (quotient (m^2) x) (quotient (m^2) y) (quotient (m^2) a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
