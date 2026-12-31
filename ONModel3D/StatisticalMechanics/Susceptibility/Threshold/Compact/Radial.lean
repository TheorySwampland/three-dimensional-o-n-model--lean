module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary

/-! Radial representation for a moving signed observation. A single
primary law supplies the geometry and all the radial operators. At the
smaller radii it suffices to use weak magnetic limits and keep the upper
bounds on their norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Bond (State Observable Magnetic)
open Uniqueness Uniqueness.Rank.Radial.Wall
open Read (back back_norm space represent)
open Read.Word.Variable (Origin Reader innerWall)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Backward)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ M Δ : ℝ}
    {s : Spacing}

/-- At a fixed radius, take a weak limit of the smaller interior shell and
then project in the limiting field. -/
theorem reader (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Input ν p u r X ρ M) (hs : s.val ≤ 1) :
    ∃ x : space Q (dimension f Q), Reader ν hS f h.pos p sc s X x ∧
      ‖x‖ ≤ M*(s.val/8)^(-ρ) := by
  obtain ⟨w,hn,ho⟩ := ha.origin hS h hk hs
  have hi := ha.inside hν hS hf h hk sc ho hs
  have sys := primary_system hν hS hf hQ
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster sys.covariance
  obtain ⟨V,hV,hV'⟩ := represent sys.positive sys.regular sys.moments sys.covariance hp
    sys.geometry hi (restrict_measurable _ _)
  exact ⟨V,⟨w,ho,fun _ => hV,hV'⟩,hV'.trans_le ((back_norm sc s w).trans hn)⟩

/-- The measurements of the common original observation identify one
backward orbit through all radii, with the same normalization throughout. -/
theorem backward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Input ν p u r X ρ M) :
    ∃ Z : ℝ → space Q (dimension f Q),
      Backward (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ Z ∧
      ∀ b : ℝ, ∀ hb : UnitRadius b, Reader ν hS f h.pos p sc ⟨b,hb.1⟩ X (Z b) := by
  classical
  have he (b : ℝ) : ∃ z : space Q (dimension f Q), ∀ hb : UnitRadius b,
      Reader ν hS f h.pos p sc ⟨b,hb.1⟩ X z ∧ ‖z‖ ≤ M*(b/8)^(-ρ) := by
    by_cases hb : UnitRadius b
    · obtain ⟨z,hz⟩ := reader (s := ⟨b,hb.1⟩) hν hS hf hQ h hk sc ha hb.2
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hb hh).elim⟩
  choose Z hZ using he
  have sys := primary_system hν hS hf hQ
  refine ⟨Z,⟨?_,M / (8:ℝ)^(-ρ),?_⟩,fun _ hb => (hZ _ hb).1⟩
  · intro a b ha' hb
    exact Reader.flow (s := ⟨a,ha'.1⟩) hν sys.regular.products sys.geometry ha'.2
      (hZ b hb).1 (hZ _ (ha'.mul hb)).1
  · intro b hb
    refine (hZ _ hb).2.trans_eq ?_
    rw [Real.div_rpow hb.1.le (by norm_num)]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
