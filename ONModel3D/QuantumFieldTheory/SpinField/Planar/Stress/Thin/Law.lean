module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Reflection

/-!
# Extraction of the scalar pin field

The cutoff, physical mesh and block size are kept on one subsequence.
Quadratic readings converge for compact tests. The full limiting law
has continuous moments, is centered and stationary, and is positive for
both coordinate and diagonal reflections.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

open NonGaussian

theorem Row.limit (r : Row ν s q μ C) (hν : IsFreeBoundaryState betaChi ν) :
    Limit ν s q μ :=
  ⟨weak r.control r.width r.converges, joint r.control r.width r.converges,
    r.pair, r.moment hν, r.center⟩

theorem Control.row (h : Control ν C) (s q : ℕ → ℕ) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧ Row ν (s ∘ φ) (q ∘ φ) P C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (eventually_ge_atTop 1))
  let t := fun j => N + j
  have ht : StrictMono t := fun _ _ hj => by unfold t; omega
  have hp (j : ℕ) : 1 ≤ q (t j) := hN _ (Nat.le_add_right _ _)
  obtain ⟨k, P, hk, hw⟩ := h.extract (s := s ∘ t) (q := q ∘ t)
    (fun j => hs _) hp
  exact ⟨t ∘ k, P, ht.comp hk, h, fun _ => hs _, fun _ => hp _,
    hq.comp (ht.comp hk).tendsto_atTop, hw⟩

theorem extract_full (hν : IsFreeBoundaryState betaChi ν) (h : Control ν C)
    (s q : ℕ → ℕ) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧
      Tendsto (laws ν s q ∘ φ) atTop (𝓝 P) ∧ Limit ν (s ∘ φ) (q ∘ φ) P := by
  obtain ⟨φ, P, hφ, r⟩ := h.row s q hs hq
  exact ⟨φ, P, hφ, r.converges, r.limit hν⟩

theorem extract (hν : IsFreeBoundaryState betaChi ν) (h : Control ν C)
    (s q : ℕ → ℕ) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧ Limit ν (s ∘ φ) (q ∘ φ) P := by
  obtain ⟨φ, P, hφ, r⟩ := h.row s q hs hq
  exact ⟨φ, P, hφ, r.limit hν⟩

/-- The twist bound supplies a common constant for arbitrary changing
pin sizes. The cutoff need not start in the positive-mesh regime. -/
theorem extract_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (s q : ℕ → ℕ) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧
      Tendsto (laws ν s q ∘ φ) atTop (𝓝 P) ∧ Limit ν (s ∘ φ) (q ∘ φ) P := by
  obtain ⟨_, h⟩ := control hν ht
  exact extract_full hν h s q hs hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
