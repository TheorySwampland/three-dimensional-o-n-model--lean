module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Regular

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Scaling.Equator.Loop.Time
open Recovery.Plane.Embedding (lattice realVector physical magnetic)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {h h₂ : Lp ℝ 2 μ.toMeasure} (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hh₂ : h₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) (hsq : ⇑h₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2)

include hb hsq in
/-- A common sequence of bounded finite readings recovers both magnetic
vectors and converges strongly to the specified coupled random variable. -/
theorem represent :
    ∃ b : ℕ → Reading,
      physical r hν hS ha hl hn hu hv (realVector h hh) =
        Light.Ultra.vector V (Reading.waveSeq b) ∧
      physical r hν hS ha hl hn hu hv (realVector h₂ hh₂) =
        Light.Ultra.vector V (Reading.waveSeq (fun n => (b n).sq)) ∧
      Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - Transport.embed r.field h ξ)^2 ∂ρ)
        atTop (𝓝 0) := by
  obtain ⟨W,hw,hW,he,hlim⟩ :=
    Embedding.lattice_real r hν hS ha hl hn h hh zero_le_one hb
  have h₂lim := Embedding.lattice_sq r hν hS ha hl hn hh₂ hb hsq hw hW hlim
  obtain ⟨b,hb₁,hb₂⟩ := Approximate.sequence ν hw hW
  refine ⟨b,?_,?_,Approximate.coupled ν r.mesh hw hW _ hb₁ ?_⟩
  · refine Reading.embed_latticeSeq_of_integral_trans hν hu hv
      (lattice r (realVector h hh)) b W hw hW hb₁ ?_
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => ?_
    have hz : (0 : ℝ) = ∫ _ : SpinConfiguration 2, (0 : ℝ) ∂ν.toMeasure := by simp
    refine hz.trans (integral_congr_ae ?_)
    filter_upwards [he n] with σ hσ
    simp [← hσ]
  · refine Reading.embed_latticeSeq_of_integral_trans hν hu hv
      (lattice r (realVector h₂ hh₂)) (fun n => (b n).sq) (fun n σ => (W n σ)^2)
      (fun n => (hw n).pow_const _) ?_ hb₂ ?_
    · intro n σ
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hW n σ) 2
    · exact h₂lim.congr fun n => integral_congr_ae (.of_forall fun _ =>
        congrArg (· ^ 2) (norm_sub_rev _ _))
  · refine hlim.limit.congr fun n => integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving h r.field] with ξ hξ
    rw [show Transport.embed r.field h ξ = h (G ξ) from hξ]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
