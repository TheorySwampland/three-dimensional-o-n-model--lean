module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Response

/-! Pass from the simultaneous response for both templates to convergence at the chosen cluster law. -/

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

open Chain.Lookup.Symmetry.Interval.Leg (DualResponse dual_trials)

def DualCompletion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) : Prop :=
    let Δ := dimension p Q
    let s := Flow.Spectrum.measured hν hS hp hw hQ
    let _ := s.system.finite 44
    let _ := s.system.finite 3
    ∀ (n m : ℕ) (_ : Nonempty (Fin n)) (e : OrthonormalBasis (Fin n) ℝ (low Q Δ 44))
      (u : OrthonormalBasis (Fin m) ℝ (sector s.system s.orthogonal 44))
      (l : Layout hν S p s e u),
      l.Projected →
      64 ≤ l.R.val*l.A →
      Flow.Room.Spacious l.first.frame l.first.tuning l.first.frame.bound →
      DualResponse (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) l

theorem DualCompletion.field {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hw : Equator.Rigid.Measured ν S p} {hQ : Q ∈ clusterLaws ν S p}
    (h : DualCompletion hν hS hp hw hQ) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  let s := Flow.Spectrum.measured hν hS hp hw hQ
  let _ := s.system.finite 44
  let _ := s.system.finite 3
  obtain ⟨n,m,hn,e,u,l,_,hl,hspan,htrial⟩ := width_at_guard hν hS hp hw hQ
  obtain ⟨k,hpanels⟩ := l.panels.exists
  obtain ⟨_,f,_,_,hroom⟩ := hpanels.exists
  let a := {l with first := f}
  obtain ⟨_,hη,hη'⟩ := ((tolerances hν hS hp hw).and (limits hν)).exists
  obtain ⟨_,htol,hsmall⟩ := (hη.and hη').exists
  have ht := dual_trials (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) (L := a)
    hsmall.letter hsmall.sample (htol hsmall) hl
  obtain ⟨σ,⟨w,θ,hw',hθ,hℓ⟩,ht'⟩ := (htrial.and ht).exists
  have heq : a.first.frame.ratio.val = l.first.frame.ratio.val := by
    change a.first.frame.period ^ a.first.frame.long = l.first.frame.period ^ l.first.frame.long
    rw [a.first.period,a.first.long,l.first.period,l.first.long]
  have hw'' : loss a.first.frame θ.val ≤ σ := by
    unfold loss at hℓ ⊢
    rw [heq]
    exact hℓ
  exact DualResponse.field (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) (L := a)
    (h n m hn e u a hl hspan hroom) hroom (ht' w θ hw' hθ hw'')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
