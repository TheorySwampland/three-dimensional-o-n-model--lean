module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Averaged

/-! Keep the two finite lists before averaging. The magnetic
substitutions and the lattice wall use the same averaged lists. -/

public section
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

open Eliminate (averaged)

omit [FiniteDimensional ℝ (low Q Δ 44)] in
theorem averaged_walls (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : Flow.Spectrum Q Δ)
    (ht : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Height.Transport.Samples hν hS p Q M m) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), ∃ δ ∈ Set.Ioo (0:ℝ) (1/100),
      low Q Δ (3+10*δ) = low Q Δ 3 ∧
      ∀ {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
        (e : OrthonormalBasis κ ℝ (low Q Δ 44)),
      ∃ (c₀ : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (M : ℝ), 0 ≤ M ∧
        ∀ A ≥ (4096:ℝ), ∀ᶠ B : ℕ in atTop, ∃ d₀ : κ → Outside →₀ ℝ,
          Wall hν S p s R e (averaged s.system s.orthogonal e c₀)
            (averaged s.system s.orthogonal e d₀) A M C δ B := by
  obtain ⟨R,hR,C,hC,hm,D,hD,q,hq,hh⟩ :=
    Height.Transport.eliminate_of_contours hν hS hp hw hQ s.system ht hs
  obtain ⟨δ,hδ,hδ',hl,h⟩ := Short.cubic hν hS hp hQ s.system
    (Meet.Restart.scales s.system.covariance) hR hC hD hq hm hh
  refine ⟨R,hR,C,hC,δ,⟨hδ,hδ'⟩,hl,?_⟩
  intro κ _ _ e
  obtain ⟨c₀,hc⟩ := s.prepare e hν hS hp hQ hR
  obtain ⟨M,hM,hB⟩ := h e (averaged s.system s.orthogonal e c₀)
  refine ⟨c₀,M,hM,fun A hA => ?_⟩
  filter_upwards [hB,hc.symmetrize.ready_averaged hν hS hp hw hQ hA] with B hb hd
  obtain ⟨d₀,hr,he⟩ := hd
  exact ⟨d₀,hr,he,hb.1,fun τ => hb.2 _ τ hr.gram hr.outer.norm hr.outer.error⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
