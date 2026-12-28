module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Obstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion

/-! Lattice selection at a point of minimum magnetic multiplicity. The
wall tests are only required at that point, and only at charges of
energy at most three. Neither a common radial label set nor a uniform
spectral separation on all cluster laws is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Thermal Selection
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}

structure ThermalInput (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop where
  bond : Bond.Recovers ν hS p
  heated : Reheat.Input ν S p hS

namespace ThermalInput

variable (h : ThermalInput ν S p hS) (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
include h hν hp

theorem onClusters : Thermal.Unit.OnClusters ν S p (Set.Iio (11/4)) := by
  intro u hu Q hstrict hl
  obtain ⟨e, he, hr⟩ := h.bond.onClusters hν hp u hu Q hstrict hl
  exact ⟨e, he.2, hr⟩

theorem scales (hQ : Q ∈ clusterLaws ν S p) : ∃ Δ, Scales Q Δ := by
  obtain ⟨Δ, _, hd⟩ := h.bond.detected hν hp hQ
  exact ⟨Δ, h.bond.scales hν hp hQ hd⟩

theorem positive : Positive betaChi (Thermal.Unit.T ν) Thermal.m :=
  Reheat.positive hν hS hp (h.onClusters hν hp) h.heated

theorem exclude {d : ℝ} {u : ℕ → ℕ} (hr : Realizes ν S p u Q)
    (hw : Exclusion.WallTest (Thermal.Unit.T ν) u d) : False := by
  obtain ⟨_, hη, _, hc, _, _, hg⟩ := h.heated.growth
  exact hw.impossible hν (h.bond.tendsto_T hν hp) h.heated.twist
    (h.positive hν hp) hg hη hc hr.strict.tendsto_atTop

end ThermalInput

/-- Each witness may have its own realization, separating marks,
collars and dose expansion. -/
def Checks (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (Y : Selection.Threshold.Fiber) : Prop :=
  ∀ d ∈ Y.bottoms, d ≤ 3 → ∃ u,
    Realizes ν S p u Q ∧ Exclusion.WallTest (Thermal.Unit.T ν) u d

theorem Checks.high {Y : Selection.Threshold.Fiber} (hc : Checks ν S p Q Y)
    (h : ThermalInput ν S p hS) (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) :
    ∀ d ∈ Y.bottoms, 3 < d := by
  intro d hd
  by_contra! hm
  obtain ⟨_, hu, he⟩ := hc d hd hm
  exact h.exclude hν hp hu he

variable {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}

/-- A least multiplicity exists before any use of the wall test. -/
theorem minimal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber) :
    ∃ X, ∀ Y, (F X).multiplicity ≤ (F Y).multiplicity := by
  classical
  obtain ⟨u, Q, hQ⟩ := exists_realization hν hS hp
  have he : ∃ n : ℕ, ∃ X, (F X).multiplicity = n :=
    ⟨_, ⟨Q, hQ.cluster⟩, rfl⟩
  obtain ⟨X, hX⟩ := Nat.find_spec he
  exact ⟨X, fun Y => hX.le.trans (Nat.find_min' he ⟨Y, rfl⟩)⟩

/-- It suffices to transport bounded energy bands at the minimizing law.
At that point the magnetic multiplicity cannot drop or increase. -/
theorem at_minimum (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : ThermalInput ν S p hS) (hb : Selection.Threshold.Physical F)
    {X : ↥(clusterLaws ν S p)} (hmin : ∀ Y, (F X).multiplicity ≤ (F Y).multiplicity)
    (hx : Checks ν S p X.val (F X)) :
    (∀ d ∈ (F X).bottoms, 3 < d) ∧
      ∀ᶠ Y in 𝓝 X, (F Y).multiplicity = (F X).multiplicity := by
  have hh := hx.high h hν hp
  exact ⟨hh, (hb.multiplicity_le hh).mono fun Y hY => le_antisymm hY (hmin Y)⟩

theorem select_at_minimum (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (h : ThermalInput ν S p hS) (hb : Selection.Threshold.Physical F)
    {X : ↥(clusterLaws ν S p)} (hmin : ∀ Y, (F X).multiplicity ≤ (F Y).multiplicity)
    (hx : Checks ν S p X.val (F X))
    (hc : (∀ d ∈ (F X).bottoms, 3 < d) →
      (∀ᶠ Y in 𝓝 X, (F Y).multiplicity = (F X).multiplicity) →
      HasChart ν S p X.val) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) X.val ∧
      clusterLaws ν S p = {X.val} := by
  obtain ⟨hh, hl⟩ := at_minimum hν hp h hb hmin hx
  exact (hc hh hl).select hν hS hp X.property

/-- Local input for magnetic drift at a minimizing cluster law. -/
structure SelectionInput (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S)
    (F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber) : Prop where
  thermal : ThermalInput ν S p hS
  physical : Selection.Threshold.Physical F
  walls : ∀ X, (∀ Y, (F X).multiplicity ≤ (F Y).multiplicity) →
    Checks ν S p X.val (F X)
  chart : ∀ X, (∀ d ∈ (F X).bottoms, 3 < d) →
    (∀ᶠ Y in 𝓝 X, (F Y).multiplicity = (F X).multiplicity) → HasChart ν S p X.val

theorem SelectionInput.select (h : SelectionInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) :
    ∃ Q, HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨X, hx⟩ := minimal hν hS hp F
  exact ⟨X.val, select_at_minimum hν hp h.thermal h.physical hx (h.walls X hx) (h.chart X)⟩

/-- The checks can be made using one reference probe even if the desired
normalization is specified by a different real test. -/
theorem SelectionInput.singleton (h : SelectionInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (q : RealTest) (hq : q ≠ 0) :
    ∃ μ : FieldLaw 2, clusterLaws ν S q = {μ} := by
  obtain ⟨Q, _, hx⟩ := h.select hν hp
  exact (full_limit_iff ν S hν hS q hq).2.2.2.1.mp
    ((full_limit_iff ν S hν hS p hp).2.2.2.1.mpr ⟨Q, hx⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
