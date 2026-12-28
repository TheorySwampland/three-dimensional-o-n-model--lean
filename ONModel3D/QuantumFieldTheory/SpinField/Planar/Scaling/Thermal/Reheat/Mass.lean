module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

/-! The unit-dose mass bound from the length window, a finite-dose
forest, angular rigidity, and two families of dipole tests. Selection
of the energy and of the inner radius takes place on the very same
heated law. No uniformity of the heat bound in that radius is needed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Critical.Interaction (Scales)
open Infrared (Dipole Row Limit Spectrum Transfer Recovery wallCost covariance)

/-- Compact nonnegative legs, separated at each end of the dipole pair. -/
structure Geometry (H A : Dipole) : Prop where
  inner : H.Admissible
  inside : H.Inside
  apart_inner : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)
  outer : A.Admissible
  distant : A.Distant
  apart_outer : Disjoint (tsupport ⇑A.1) (tsupport ⇑A.2)

/-- Spectral and recovery data on the physical lattice realization.
The endpoint energy is read from the radial expansions. Its continuity
on the cluster set will follow from their uniform remainder. -/
def Spectral (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (H A : Dipole) : Prop :=
  ∃ (α : ℝ) (E : FieldLaw 2 → ℝ), 0 < α ∧ Spectrum P G E H A α ∧
    (∀ Y ∈ Infrared.cluster P G, E Y ≤ 11 / 4) ∧
    ∀ d : ℝ → ℝ, (∀ (s : ℕ → ℝ) (Y : FieldLaw 2) (Δ e : ℝ),
      Limit P G d s Y Δ e → Scales Y Δ ∧ e = E Y) →
      Transfer P G d (wallCost L G H) α ∧ Recovery L P G d H A α

/-- Test the angular deficit along this orbit. Only the equality case
on a limiting orbit has to imply scale invariance. -/
def Trace (P : FieldLaw 2) (G : ℝ → ℝ) : Prop :=
  ∃ δ : FieldLaw 2 → ℝ, Angular P G δ ∧ ∀ Y ∈ Infrared.cluster P G,
    (∀ t, δ (flow Y (profile Y) t) = 0) → ∃ Δ : ℝ, Scales Y Δ

/-- The infrared pair can be selected after obtaining the endpoint
dimensions. Heat control is required only at arbitrarily large fixed
inner radii. The orders and all constants may depend on the radius. -/
structure Response (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : ℕ → ℕ)
    (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) : Prop where
  trace : Trace P G
  radial : (∀ Y ∈ Infrared.cluster P G, ∃ Δ : ℝ, Scales Y Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4) →
    ∃ H A : Dipole, Geometry H A ∧ Spectral L P G H A
  heat : ∀ H A : Dipole, Geometry H A → ∃ᶠ r : ℝ in atTop, Heat.Source ν 1 u P G H A r

/-- Physical hypotheses for the uniform mass bound. The last condition
uses the original realizing sequence and may use its full joint
convergence. The orbit estimates are obtained from the other inputs. -/
structure Input (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop where
  twist : Current.BoundedTwist
  forest : ∀ᶠ M in atTop, Dose.Forest ν (Unit.T ν) M
  wire : Nonempty Length.Wire.Input
  meeting : Nonempty (Length.Meeting 1)
  returns : Length.NoPlateau
  response : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η, Orbit P (profile P) η →
      Response ν u (h.lattice hS) P (profile P)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {G : ℝ → ℝ} {η : ℝ}

/-- The charge ratio is controlled by the same meeting and wiring
estimates, before the strict exponents have been obtained. -/
theorem Input.comparison {hS : IsRawField S} (h : Input ν S p hS) :
    ∃ M : ℝ, 0 ≤ M ∧ Length.Comparison 1 M := by
  obtain ⟨hw⟩ := h.wire
  obtain ⟨hm⟩ := h.meeting
  exact hw.comparison hm

/-- Both uniform powers in the length window. The same critical
twist bound also controls the arm and the heated pinning cost. -/
theorem Input.growth {hS : IsRawField S} (h : Input ν S p hS) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Growth η c C := by
  obtain ⟨hw⟩ := h.wire
  obtain ⟨hm⟩ := h.meeting
  obtain ⟨M, hM, hcomp⟩ := h.comparison
  exact Length.growth_of_twist hw hm hM hcomp h.returns h.twist

/-- Exclusion on a single orbit. The common exponent gap is tested
on the dyadic sequence chosen by the infrared estimate. -/
theorem exclude_orbit (hS : IsRawField S) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (hB : Current.BoundedTwist)
    (ho : Orbit P G η) (hr : Response ν u (h.lattice hS) P G) : False := by
  obtain ⟨δ, hd, ht⟩ := hr.trace
  have hall (Y) (hY : Y ∈ Infrared.cluster P G) := ho.scales hd ht hY
  obtain ⟨H, A, hw, α, E, hα, hspec, he, hb⟩ := hr.radial hall
  have hs (Y) (hY : Y ∈ Infrared.cluster P G) : ∃ Δ : ℝ, Scales Y Δ := by
    obtain ⟨Δ, hΔ, _⟩ := hall Y hY
    exact ⟨Δ, hΔ⟩
  obtain ⟨C, hC, hcut⟩ := h.pinning hS hT zero_lt_one hB
  obtain ⟨d, hl⟩ := h.line_of_orbit hS hT zero_lt_one hw.inner hw.inside hw.outer hw.distant
    ho hs hα (hspec.continuousOn hα ho hs) he hC hcut
    (fun d hd => ⟨hspec.coupled hd, hb d hd⟩)
  obtain ⟨r, hx, hr', R, hR, c, hcp, hlo⟩ := ((hr.heat H A hw).and_eventually
    ((eventually_gt_atTop (0 : ℝ)).and hl.eventually_lower)).exists
  have hA : Heat.Separated A := ⟨hw.outer.1.1, hw.outer.2.1, hw.apart_outer⟩
  obtain ⟨K, _, hhi⟩ := hx.dyadic ho.strict.relative hA hr' hR
  exact incompatible_dyadic (cov := fun j => covariance P G H A r (2^j * R))
    hR hcp (hlo.and hhi)

/-- Uniform lower bound on the integers, in the actual thermal unit.
A hypothetical collapsing sequence first produces a pair of laws in
the same probe unit, then a nondegenerate orbit of the heated one. -/
theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4))) (hw : Input ν S p hS) :
    Positive betaChi (Unit.T ν) m := by
  by_contra hneg
  have hT := Unit.tendsto_T hν hS hp hs
  obtain ⟨u, Q, P, h, hz⟩ := exists_heated_of_not_positive hν hS hp hT hneg
  obtain ⟨η, hη, c, hc, C, hC, hg⟩ := hw.growth
  obtain ⟨hn, ho⟩ := actual hν hS hp hs hw.twist hw.forest zero_le_one h hz hg hη hc hC
  exact exclude_orbit hS h hT hw.twist ho (hw.response u Q P h hz hn η ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
