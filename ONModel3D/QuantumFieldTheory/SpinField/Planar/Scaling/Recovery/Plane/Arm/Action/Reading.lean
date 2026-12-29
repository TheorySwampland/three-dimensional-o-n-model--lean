module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Approximate

/-! Finite readings of bounded real magnetic vectors on the full
ergodic plane. Mean-square error identifies the corresponding
physical vector in the ultraproduct. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Separation.Transfer (Square)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include r hν hS ha hl hn in
theorem reading (h : Lp ℝ 2 μ.toMeasure) (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) :
    ∃ b : ℕ → Reading, Square ρ (fun n ξ => (b n).value (π n ξ)) (⇑h ∘ G) := by
  obtain ⟨W, hW, hw, _, hlim⟩ :=
    Embedding.lattice_real r hν hS ha hl hn h hh zero_le_one hb
  obtain ⟨b, hbound, _⟩ := Hole.Approximate.sequence ν hW hw
  have hae : ⇑(Transport.embed r.field h) =ᵐ[ρ] (⇑h ∘ G) :=
    Lp.coeFn_compMeasurePreserving h r.field
  have ht : Tendsto (fun n => ∫ ξ, (W n (π n ξ) - Transport.embed r.field h ξ)^2 ∂ρ)
      atTop (𝓝 0) :=
    hlim.limit.congr fun n => integral_congr_ae (hae.mono fun ξ he => by simp only [he, Function.comp_apply])
  have hr := Hole.Approximate.coupled ν r.mesh hW hw (Transport.embed r.field h) hbound ht
  refine ⟨b, hlim.fixed, fun n => ?_, hr.congr fun n => ?_⟩
  · exact (MemLp.of_bound (Hole.Approximate.measurable_value (b n)).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((b n).le_one _))).comp_measurePreserving (r.mesh n)
  · exact integral_congr_ae (hae.mono fun ξ he => by simp only [he, Function.comp_apply])

variable {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

theorem represented (b : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (hb : Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Light.Ultra.vector V (Reading.waveSeq b) = Embedding.physical r hν hS ha hl hn hu hv x := by
  have hd := Embedding.Local.distance r hν hS ha hl hn hu hv b x hx
  have hz := tendsto_nhds_unique hd (hb.mono_left hu)
  exact dist_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action
end
