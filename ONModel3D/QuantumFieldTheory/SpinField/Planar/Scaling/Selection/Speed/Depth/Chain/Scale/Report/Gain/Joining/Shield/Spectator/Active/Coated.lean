module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Generated

/-! Keep the upper admissible width of the original short panel while selecting the renewal input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

open Chain.Lookup.Symmetry.Interval.Leg (RoutedTrial SelectedTrial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

set_option maxHeartbeats 2400000
set_option maxRecDepth 6144
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024


open Chain.Lookup.Symmetry.Interval.Leg (RenewalSigned)

def UniformCoated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) : Prop :=
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    ∀ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      l.Projected →
      64 ≤ l.R.val*l.A →
      l.Allows (fun a => ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ), Limits hν ε η →
        ∃ᶠ σ in 𝓝[>] (0:ℝ), ∀ w : CutWidths a.a σ, ∀ θ₁ : Flow.Wide,
          w.outer.val < θ₁.val → θ₁.val ≤ 1/10 → loss a.first.frame θ₁.val ≤ σ →
          RenewalSigned (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) a ε η σ w)

theorem UniformSigned.coated {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hw : Equator.Rigid.Measured ν S p} {hQ : Q ∈ clusterLaws ν S p}
    (h : UniformSigned hν hS hp hw hQ) : UniformCoated hν hS hp hw hQ := by
  intro n m hn e u l hl hspan
  filter_upwards [h n m hn e u l hl hspan] with k hk
  filter_upwards [hk] with T ht f hf hT hroom
  refine (ht f hf hT hroom).mono fun ε hε => hε.mono fun η hη he => ?_
  exact (hη he).mono fun σ hσ w _ _ _ _ => hσ w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
