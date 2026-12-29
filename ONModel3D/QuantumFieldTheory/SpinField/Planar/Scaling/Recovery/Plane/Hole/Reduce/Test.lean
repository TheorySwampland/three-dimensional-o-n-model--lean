module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Footprint (planeLift)
open Stress.Fixed.Gap.Report (Test)
open Strong.Magnetic (info)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open StatisticalMechanics
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {h : Lp ℝ 2 μ.toMeasure}
    (hB : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v))
      2 μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1)

private theorem depends {D : Set Site} {f : SpinConfiguration 2 → ℝ}
    (hf : Measurable[Cell.information D] f) : DependsOn f D := by
  obtain ⟨g,_,he⟩ := Measurable.exists_eq_measurable_comp
    (f := D.domRestrict (π := fun _ => Spin 2)) hf
  rw [he]
  intro σ τ hστ
  exact congrArg g (funext fun j => hστ j.val j.prop)

include hν hS ha hl hn hre him hB hb

theorem tests (n : ℕ) :
    ∃ (F : ℕ → SpinConfiguration 2 → ℝ) (y : ℕ → Lp ℝ 2 ρ),
      (∀ i, Test (F i) 1) ∧
      (∀ i, DependsOn (F i) (location (a i) ⁻¹' Local.neighborhood u v n)) ∧
      (∀ i, ⇑(y i) =ᵐ[ρ] F i ∘ π i) ∧ Tendsto y atTop (𝓝 (Transport.embed r.field h)) := by
  let D := Local.neighborhood u v n
  have hD := r.box hν hS ha hl hn (Local.neighborhood_rectangular hre him n)
  have hle : Separation.Boundary.germ (planeLift '' Local.rectangle u v) ≤ info D := by
    rw [Local.germ_eq hre him]
    exact iInf_le _ n
  have hx : h ∈ Transport.record μ.toMeasure hD.limit := lpMeas_mono μ.toMeasure hle hB
  have ht := r.germ_limit (J := ⟨info D,hD.limit⟩) hD
    (tendsto_const_nhds (x := Transport.embed r.field h))
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at ht
  have hb' : ∀ᵐ ξ ∂ρ, |Transport.embed r.field h ξ| ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving h r.field,
      r.field.quasiMeasurePreserving.ae hb] with ξ hξ hξ'
    rw [show Transport.embed r.field h ξ = _ from hξ]
    exact hξ'
  choose F hf hF he using fun i =>
    Contact.bounded_realization (r.mesh i) (hD.le i) zero_le_one hb'
  exact ⟨F,_,fun i => ⟨(hf i).mono (hD.le i) le_rfl,hF i⟩,fun i => depends (hf i),he,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
