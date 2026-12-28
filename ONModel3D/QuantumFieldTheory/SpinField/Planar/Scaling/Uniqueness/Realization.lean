module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
import Mathlib.Tactic.Linarith

/-! The thermal experiment only has to be applied on one critical
realization. Its mass input holds at every sufficiently large integer,
even at the shorter scales used to amplify the dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical NonGaussian Thermal Filter MeasureTheory
open scoped Topology

/-- A realization of the probe law at reciprocal integer spacings,
including convergence of all joint moments. -/
structure Realizes (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (u : ℕ → ℕ) (Q : FieldLaw 2) : Prop where
  strict : StrictMono u
  pos : ∀ i, 0 < u i
  limit : HasFieldLimit atTop
    (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (pos i))) Q

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem Realizes.cluster (h : Realizes ν S p u Q) : Q ∈ clusterLaws ν S p :=
  ⟨_, vanishing_reciprocal h.strict h.pos, h.limit.1⟩

theorem exists_realization (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : ∃ u Q, Realizes ν S p u Q := by
  have hs : StrictMono (fun n : ℕ => n + 1) := strictMono_id.add_const 1
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp
    (vanishing_reciprocal hs Nat.succ_pos)
  exact ⟨_, Q, hs.comp hk, fun i => Nat.succ_pos (k i), hl⟩

/-- A single pair of end windows and a single cut law for a proposed
extra charge. The order allows the choice of the disappearing endpoint
to depend on the fixed dose. -/
def LowTest (T : ℕ → ℝ) (u : ℕ → ℕ) (d : ℝ) : Prop :=
  ∃ (Ω ι : Type) (_ : MeasurableSpace Ω) (t : Exclusion.Test Ω ι T u d),
    ∀ q > 0, ∃ e, Nonempty (Exclusion.Expansion t q e)

variable {D : FieldLaw 2 → Set ℝ} {γ : ℝ}

/-- Nonmagnetic bottoms may depend on the particular cluster point. -/
theorem Realizes.energy (h : Realizes ν S p u Q)
    (hT : Tendsto (Thermal.Unit.T ν) atTop atTop)
    (hscale : Thermal.Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hp : Positive betaChi (Thermal.Unit.T ν) m)
    (hγ : 1 / 2 < γ)
    (ht : ∀ d ∈ D Q, d < 6 * γ → LowTest (Thermal.Unit.T ν) u d) :
    ∀ d ∈ D Q, 6 * γ ≤ d ∧ 3 < d := by
  obtain ⟨e, _, hr⟩ := hscale.ratio h.strict h.limit
  intro d hd
  have he : 6 * γ ≤ d := by
    by_contra! hlt
    obtain ⟨Ω, ι, s, t, ha⟩ := ht d hd hlt
    exact t.impossible hT h.strict.tendsto_atTop hr hp (t.vanishes_of_expansion ha)
  exact ⟨he, lt_of_lt_of_le (by linarith only [hγ]) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
