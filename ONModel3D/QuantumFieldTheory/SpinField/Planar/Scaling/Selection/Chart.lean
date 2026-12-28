module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Analytic

/-! Local selection at a point of minimum multiplicity. The extra-charge
bottoms enter as a set of real numbers at each law, so no matching
between the characters of different limits is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory UniqueCFT.Rigidity
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

/-- A single chart on the logarithmic mesh. The error term is relative
to the local force, with a quadratic remainder in the actual speed. -/
def HasChart (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ (s₀ ℓ β : ℝ) (H : ℝ → ℝ),
    0 ≤ s₀ ∧ 0 < ℓ ∧ 0 < β ∧ Speed.Envelope H ℓ ∧
    (∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing)) ∧
    ∃ (E : Type) (_a : NormedAddCommGroup E) (_s : NormedSpace ℝ E)
      (_d : FiniteDimensional ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E) (x : ℕ → E),
      Relative G f ∧ AnalyticAt ℝ f 0 ∧
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
        HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
        ∃ c > (0 : ℝ), ∃ b : ℝ, Drift (map σ atTop) x
          (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) f c b

theorem HasChart.select (h : HasChart ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨s₀, ℓ, β, H, hs, hℓ, hβ, hH, hv, E, a, s, d, G, f, x, hg, hf, hx⟩ := h
  have he := select_of_analytic_drift hν hS hp hQ hs hℓ hβ hH hv hg hf hx
  exact ⟨he.1, he.2.1⟩

/-- On an open piece without a cubic bottom it suffices to build the
chart at points of locally constant magnetic multiplicity. -/
theorem select_of_open_piece (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (D : FieldLaw 2 → Set ℝ) (m : FieldLaw 2 → ℕ)
    (hex : ∃ P ∈ clusterLaws ν S p, 3 ∉ D P)
    (ho : ∀ P ∈ clusterLaws ν S p, 3 ∉ D P →
      ∀ᶠ R in 𝓝[clusterLaws ν S p] P, 3 ∉ D R ∧ m R ≤ m P)
    (hc : ∀ P ∈ clusterLaws ν S p, 3 ∉ D P →
      (∀ᶠ R in 𝓝[clusterLaws ν S p] P, 3 ∉ D R ∧ m R = m P) → HasChart ν S p P) :
    ∃ P, HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} := by
  classical
  obtain ⟨Y, hY, hy⟩ := hex
  have h : ∃ k, ∃ P ∈ clusterLaws ν S p, 3 ∉ D P ∧ m P = k :=
    ⟨m Y, Y, hY, hy, rfl⟩
  obtain ⟨P, hP, hp', hmin⟩ := Nat.find_spec h
  refine ⟨P, (hc P hP hp' ?_).select hν hS hp hP⟩
  filter_upwards [ho P hP hp', self_mem_nhdsWithin] with R hr hR
  exact ⟨hr.1, le_antisymm hr.2 (hmin.le.trans (Nat.find_min' h ⟨R, hR, hr.1, rfl⟩))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
