module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel.Realization

/-! At a single primary law the same vector gives the limiting response,
the simple first centered neutral band and the scalar three-point coefficient. -/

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
open Dose.Neutral.Dipole (vacuum base amplitude)
open Dose.Recovery (candidate response)
open Bond.Stationary (spinLaw)
open Planar.Stress.Fusion.Odd (Full)
open Infrared.Channel (ground)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f)
include hν hS hf hQ

theorem standard :
    let K := normalizedKernel Q
    let Δ := dimension f Q
    let e := candidate f Q
    1 ≤ e ∧ e < 11/4 ∧ Infrared.Channel.Floor K Δ e ∧
      Infrared.Spin.Sector (Infrared.Pair.centered K Δ) ∧ Full K Δ ∧
      FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)) ∧
      ∃ μ, ∃ r : Bond.Radial (spinLaw Q) Δ μ, r.K = K ∧
        NonGaussian.Pairing.WordBound (spinLaw Q) ∧
        OrthogonalLaw ((spinLaw Q).map (fun ω => r.unit.val • ω)) := by
  obtain ⟨hP,ht,hl,hu,hc,hk,_,hs,hfull,hb⟩ := row hν hS hf hQ
  have hm := Infrared.Wedge.Kernel.realization hS hP ht hl hu.le hc
  rw [hk] at hm
  obtain ⟨_,r,hr,hg,_,⟨hv,_⟩,_⟩ := spectral hν hS hf hQ
  have hfloor := hv.floor hg
  rw [hr] at hfloor
  exact ⟨hv.energy.1.le,hv.energy.2,hfloor,hs,hfull,hb _,hm⟩

theorem primary :
    let Δ := dimension f Q
    let e := candidate f Q
    ∃ (μ : Crossing.Spectrum) (r : Bond.Radial Q Δ μ), r.K = normalizedKernel Q ∧
      Geometry r.K Δ ∧
      ∃ y, Visible r e y ∧ Bottom r.K Δ e ∧ front r.K Δ e = ℝ ∙ y ∧
        (∃ a > e, front r.K Δ a = ℝ ∙ y) ∧
        (∀ {u}, ∀ h : Realizes ν S f u Q, ∀ s : ℝ, 0 < s → s ≤ 1 →
          Tendsto (response u h.pos s) (𝓝[>] 0) (𝓝 (amplitude r.K Δ e y * s^e))) ∧
        let ε := ‖y‖⁻¹ • y
        ‖ε‖ = 1 ∧ ε ∈ Dose.Leg.Insert.neutral r.K Δ ∧ Eigen (magneticExtension r.K) Δ e ε ∧
          ⟪ε,vacuum r.K Δ⟫_ℝ = 0 ∧ 0 < ‖y‖ ∧ ⟪ε,base r.K Δ⟫_ℝ = ‖y‖ ∧
          Infrared.Wedge.DipoleLaw r.K Δ e ε := by
  obtain ⟨μ,r,hr,hg,y,⟨hv,hy⟩,_⟩ := spectral hν hS hf hQ
  obtain ⟨hb,hl,ha⟩ := first_line hν hS hf hQ hr rfl hv
  have ho := Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ.1) r.unit.val
  exact ⟨μ,r,hr,hg,y,hv,hb,hl,ha,hy,hv.coupling hg ho⟩

variable (g : Geometry (normalizedKernel Q) (dimension f Q))

theorem level : ∃ a : ℝ, Infrared.Correlation.Level g (candidate f Q) a := by
  obtain ⟨hP,ht,hl,hu,hc,hk,hbottom,_⟩ := row hν hS hf hQ
  have h := Infrared.Correlation.heated hS hP ht hl hu.le hc
  rw [hk,hbottom] at h
  exact h g

theorem line :
    let K := normalizedKernel Q
    let Δ := dimension f Q
    let e := candidate f Q
    Bottom K Δ e ∧ front K Δ e = ℝ ∙ ground g e ∧
      (∃ a > e, front K Δ a = ℝ ∙ ground g e) ∧ ground g e ≠ 0 := by
  obtain ⟨_,r,hr,hg,y,⟨hv,_⟩,_⟩ := spectral hν hS hf hQ
  obtain ⟨hb,hl,a,ha,ha'⟩ := first_line hν hS hf hQ hr rfl hv
  let e := candidate f Q
  let Δ := dimension f Q
  suffices ∀ h : Geometry r.K Δ, Bottom r.K Δ e ∧
      front r.K Δ e = ℝ ∙ ground h e ∧
      (∃ b > e, front r.K Δ b = ℝ ∙ ground h e) ∧ ground h e ≠ 0 by
    rw [hr] at this
    exact this g
  intro h
  have ht : ((1/2:ℝ)^e) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hs : ℝ ∙ y = ℝ ∙ ground h e := by
    rw [hv.ground h]
    apply le_antisymm <;> apply Submodule.span_le.mpr <;>
      apply Set.singleton_subset_iff.mpr <;> apply Submodule.mem_span_singleton.mpr
    · exact ⟨_,smul_inv_smul₀ ht y⟩
    exact ⟨_,rfl⟩
  refine ⟨hb,hl.trans hs,⟨a,ha,ha'.trans hs⟩,?_⟩
  rw [hv.ground h]
  exact smul_ne_zero (inv_ne_zero ht) hv.nonzero

theorem ground_ne : ground g (candidate f Q) ≠ 0 := (line hν hS hf hQ g).2.2.2

theorem on_line (v : Magnetic (normalizedKernel Q) (dimension f Q))
    (hn : v ∈ Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q))
    (hc : ⟪v,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0)
    (hb : v ∈ Band (magneticExtension (normalizedKernel Q)) (dimension f Q) (candidate f Q)) :
    v ∈ ℝ ∙ ground g (candidate f Q) := by
  rw [← (line hν hS hf hQ g).2.1]
  exact ⟨Angular.Level.centered_iff.mpr ⟨hn,hc⟩,hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
