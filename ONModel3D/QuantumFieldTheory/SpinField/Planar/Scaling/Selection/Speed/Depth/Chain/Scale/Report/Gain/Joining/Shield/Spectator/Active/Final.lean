module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Result

/-! Use the same first width and the entire signed trial tail to reach field convergence. -/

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


open Chain.Lookup.Symmetry.Interval.Leg (RenewalEntire)

def UniformEntire (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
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
          RenewalEntire (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) a ε η σ w)

open Chain.Lookup.Symmetry.Interval.Leg (entire_route)

theorem UniformEntire.field {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hw : Equator.Rigid.Measured ν S p} {hQ : Q ∈ clusterLaws ν S p}
    (h : UniformEntire hν hS hp hw hQ) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  let s := Flow.Spectrum.measured hν hS hp hw hQ
  let _ := s.system.finite 44
  obtain ⟨n,m,hn,e,u,l,_,hl,hspan,htrial⟩ := width_at_guard hν hS hp hw hQ
  obtain ⟨k,hpanels,hallow⟩ := (l.panels.and (h n m hn e u l hl hspan)).exists
  obtain ⟨_,⟨f,hf,hT,hroom⟩,ha⟩ := (hpanels.and hallow).exists
  let a := {l with first := f}
  have he := ha f hf hT hroom
  obtain ⟨ε,hη,hη'⟩ := (he.and_eventually (limits hν)).exists
  obtain ⟨η,hσ,hsmall⟩ := (hη.and_eventually hη').exists
  obtain ⟨σ,hr,⟨w,θ,ht,hθ,hℓ⟩,hs⟩ := ((hσ hsmall).and_eventually
    (htrial.and (entire_route a hsmall.letter hsmall.sample hl hroom))).exists
  have heq : a.first.frame.ratio.val = l.first.frame.ratio.val := by
    change a.first.frame.period ^ a.first.frame.long = l.first.frame.period ^ l.first.frame.long
    rw [a.first.period,a.first.long,l.first.period,l.first.long]
  have hw' : loss a.first.frame θ.val ≤ σ := by
    unfold loss at hℓ ⊢
    rw [heq]
    exact hℓ
  exact hs w θ ht hθ hw' (hr w θ ht hθ hw')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
