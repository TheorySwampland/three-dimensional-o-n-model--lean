module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Coupling
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The positive cone on two copies sees every centered neutral state
at the first energy. The spectral gap here is local to the given law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open NonGaussian (betaChi twoPoint)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel Growth)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace
open Angular.Level (front Bottom)
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum vacuum_orthogonal vacuum_unit)
open Dose.Recovery (candidate)
open Bond.Stationary (spinLaw)
open Planar.Stress.Fusion.Odd (Full)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ d : ℝ} {μ : Crossing.Spectrum} {r : Bond.Radial Q Δ μ}
    {y : Magnetic r.K Δ}

theorem Visible.line (hv : Visible r d y)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f)
    (p : Angular.Profile r.K Δ) (ha : Angular.Paired p r.upper)
    (hs : Infrared.Spin.Sector (Infrared.Pair.centered r.K Δ)) (hu : Full r.K Δ)
    (hb : ∀ a, FiniteDimensional ℝ (Band (magneticExtension r.K) Δ a)) :
    Bottom r.K Δ d ∧ front r.K Δ d = ℝ ∙ y ∧ ∃ a > d, front r.K Δ a = ℝ ∙ y := by
  have hp := Angular.Level.orbit_preserved p r.upper (Angular.Initial.in_skew p r.upper)
  have hi := Angular.Level.cone_seeded p r.upper (Angular.Initial.seeded p.geometry)
  have hc := Angular.Level.orbit_acute ha
  have h₀ := one_pos.trans hv.energy.1
  have he := hv.floor p.geometry
  have hm := hp.minimum hi hc (vacuum_unit r p.geometry) h₀.le he (hb d)
  have : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ d) := hb d
  have : FiniteDimensional ℝ (front r.K Δ d) :=
    Submodule.finiteDimensional_of_le
      (show front r.K Δ d ≤ Band (magneticExtension r.K) Δ d from inf_le_right)
  have hr := Angular.Level.rank hν hS hf hQ r hm hp hi hc he hs hu (hb (Δ+1))
    hv.energy.1.le (hv.energy.2.trans (by norm_num))
  have hy : y ∈ front r.K Δ d :=
    ⟨Angular.Level.centered_iff.mpr ⟨hv.neutral p.geometry,
      vacuum_orthogonal r p.geometry hv.profile.eigen h₀⟩,hv.profile.eigen.band⟩
  have hh : front r.K Δ d = ℝ ∙ y := by
    refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hy)) ?_).symm
    rwa [finrank_span_singleton hv.nonzero]
  obtain ⟨a,ha,_,ha'⟩ := band_gap p.geometry.conformal p.geometry.bounded (lt_add_one d) (hb _)
  exact ⟨hm,hh,a,ha,by rw [front,ha']; exact hh⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f)
include hν hS hf hQ

/-- Make the conversion to the axial unit once. In particular the
same law can be used in both four-point crossing and the positive
angular test, without selecting any other cluster. -/
theorem row :
    let D := dimension f Q
    let K := normalizedKernel Q
    spinLaw Q ∈ Reheat.family S ∧ Scales (spinLaw Q) D ∧
      1/2 < D ∧ D < 3/4 ∧ Conformal (Reheat.componentKernel (spinLaw Q)) D ∧
      Reheat.componentKernel (spinLaw Q) = K ∧
      Infrared.Channel.bottom K D = candidate f Q ∧
      Infrared.Spin.Sector (Infrared.Pair.centered K D) ∧ Full K D ∧
      ∀ a, FiniteDimensional ℝ (Band (magneticExtension K) D a) := by
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hf).mp hQ.1
  obtain ⟨hs,hc⟩ := Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ
  obtain ⟨_,hg⟩ := Growth.of_twist hν Planar.Current.bounded_twist
  obtain ⟨hl,hu,hp,_⟩ := hg.calibrated hν hS hf hQ.1 hs
  have hlow : 1/2 < dimension f Q := by linarith only [hl,hg.gap]
  have hhigh : dimension f Q < 3/4 := by linarith only [hu,hg.gap]
  have hP : spinLaw Q ∈ Reheat.family S := ⟨_,_,_,Bond.Stationary.row hν hS hf h hp⟩
  have ht := Bond.Stationary.spin_scales hp hs
  have hk := Bond.Stationary.kernel hν hS hf hQ.1 hp
  have hcon := Equator.Rigid.normalized_conformal hc
  rw [← hk] at hcon
  obtain ⟨_,hη,_,hc₀,_,_,hb⟩ := Length.Remote.growth Planar.Current.bounded_twist
  refine ⟨hP,ht,hlow,hhigh,hcon,hk,?_⟩
  dsimp only [candidate]
  rw [← hk]
  exact ⟨Infrared.Channel.bottom_eq hS hP ht hlow hhigh.le hcon,
    Infrared.Pair.heated hS hP ht hlow.le hcon,
    Infrared.Transit.full hb hη hc₀ hS hP ht hlow hhigh.le hcon,
    Infrared.Wall.finite hS hP ht hlow.le hcon⟩

theorem first_line
    (hr : r.K = normalizedKernel Q) (hd : Δ = dimension f Q) (hv : Visible r d y) :
    Bottom r.K Δ d ∧ front r.K Δ d = ℝ ∙ y ∧ ∃ a > d, front r.K Δ a = ℝ ∙ y := by
  obtain ⟨p,hu,ha⟩ := angular hν hS hf hQ
  obtain ⟨_,_,_,_,_,_,_,hs,hfull,hb⟩ := row hν hS hf hQ
  subst Δ
  rw [← hr] at hs hfull hb
  have hx : ∃ p : Angular.Profile r.K (dimension f Q), Angular.Paired p hu := by
    rw [hr]
    exact ⟨p,ha⟩
  obtain ⟨p,ha⟩ := hx
  exact hv.line hν hS hf hQ.1 p ha hs hfull hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
