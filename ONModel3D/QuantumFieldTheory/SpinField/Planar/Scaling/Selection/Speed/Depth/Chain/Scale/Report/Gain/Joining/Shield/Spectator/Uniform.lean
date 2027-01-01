module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Uniform

/-! Reduce the physical conclusion to renewal on a common first frame with arbitrarily large reserved costs. -/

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


open Chain.Lookup.Symmetry.Interval.Leg (RenewalInput)

def UniformPriced (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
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
        ∃ᶠ σ in 𝓝[>] (0:ℝ), ∀ w : CutWidths a.a σ,
          RenewalInput (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) a ε η σ w)

theorem UniformPriced.field {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hw : Equator.Rigid.Measured ν S p} {hQ : Q ∈ clusterLaws ν S p}
    (h : UniformPriced hν hS hp hw hQ) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  let s := Flow.Spectrum.measured hν hS hp hw hQ
  let _ := s.system.finite 44
  obtain ⟨n,m,hn,e,u,l,hl,hspan,hp'⟩ := selected_priced hν hS hp hw hQ
  obtain ⟨a,hroom,_,_,⟨ε₀,hε₀,htrial⟩,he⟩ :=
    (hp'.and (h n m hn e u l hl hspan)).pick hl hspan
  have hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ ε₀ :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hε₀)
  obtain ⟨ε,hη,hε,hη'⟩ := (he.and_eventually (hs.and (limits hν))).exists
  obtain ⟨η,hσ,hsmall⟩ := (hη.and_eventually hη').exists
  obtain ⟨σ,hr,w,ht⟩ := ((hσ hsmall).and_eventually
    (htrial ε ⟨hsmall.letter,hε⟩ η hsmall.sample)).exists
  exact SelectedTrial.of_input a hroom ht (hr w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
