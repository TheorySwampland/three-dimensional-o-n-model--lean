module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Result

/-! Choose one physical wall for both the continuum substitutions
and the expanded lattice measurements at each sufficiently long ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label sampleMesh)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside diagram)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C M δ A : ℝ} {R : Spacing} {B : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
    {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

/-- The spectral and lattice estimates use the very same pair of templates.
The cut unit can be chosen after the radius and the long ratio are fixed. -/
structure Wall (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (s : Flow.Spectrum Q Δ) (R : Spacing) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (A M C δ : ℝ) (B : ℕ) : Prop where
  ready : Flow.Ready s e c d A B
  weight : ∀ᶠ K : ℝ in atTop, 0 < K ∧ Diagram.Weight.Bound K
    (fun ω : Graph A B => diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val)
  price : (B:ℝ)^(-(3+4*δ)) ≤ Flow.markPrice B
  effective : ∀ τ : Spacing, ∃ U ∈ 𝓝 Q,
    ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
      Height.Effective e ν M C (3+6*δ) B i
        (Short.inner hν R τ Δ c i) (Short.outer hν R τ Δ d i)

omit [FiniteDimensional ℝ (low Q Δ 44)] in
theorem walls (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : Flow.Spectrum Q Δ)
    (ht : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Height.Transport.Samples hν hS p Q M m) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), ∃ δ ∈ Set.Ioo (0:ℝ) (1/100),
      low Q Δ (3+10*δ) = low Q Δ 3 ∧
      ∀ {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
        (e : OrthonormalBasis κ ℝ (low Q Δ 44)),
      ∃ (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (M : ℝ), 0 ≤ M ∧
        ∀ A ≥ (4096:ℝ), ∀ᶠ B : ℕ in atTop, ∃ d, Wall hν S p s R e c d A M C δ B := by
  obtain ⟨R,hR,C,hC,hm,D,hD,q,hq,hh⟩ :=
    Height.Transport.eliminate_of_contours hν hS hp hw hQ s.system ht hs
  obtain ⟨δ,hδ,hδ',hl,h⟩ := Short.cubic hν hS hp hQ s.system
    (Meet.Restart.scales s.system.covariance) hR hC hD hq hm hh
  refine ⟨R,hR,C,hC,δ,⟨hδ,hδ'⟩,hl,?_⟩
  intro κ _ _ e
  obtain ⟨c,hc⟩ := s.prepare e hν hS hp hQ hR
  obtain ⟨M,hM,hB⟩ := h e c
  refine ⟨c,M,hM,fun A hA => ?_⟩
  filter_upwards [hB,hc.ready hν hS hp hw hQ hA] with B hb hd
  obtain ⟨d,hr,he⟩ := hd
  exact ⟨d,hr,he,hb.1,fun τ => hb.2 d τ hr.gram hr.outer.norm hr.outer.error⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
