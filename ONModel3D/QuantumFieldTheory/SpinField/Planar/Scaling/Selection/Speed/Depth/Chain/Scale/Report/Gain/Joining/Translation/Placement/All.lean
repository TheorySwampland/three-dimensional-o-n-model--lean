module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Checked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Earlier

/-! The same chosen stopping sequence serves every fixed layer of the unpriced tree, including all descendants outside the Euclidean chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Joining.Experiment (Sample)
open Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable [Nonempty A] {Y : Reader (Word A m)} {H : Word A m → Law A}
    {P : Decoder Index A} {Δ : ℝ} {k N : ℕ} {Z : Finset Site}
    {q : Sequence (normalizedLaw Q) Y} {z : Site}

variable {h : ℕ} {B : Type} [Fintype B] {R : Reader B} {u : Decoder Index A}
    {d : Cell (normalizedLaw Q) R V} {j : ℕ → ℕ} {a : ℕ → Sample A m}
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)

open Experiment.Pixels (rawSites)

theorem external_all (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hg : 0 < Uniqueness.Rank.Radial.Wall.Read.gain Q)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hd : Outer (normalizedLaw Q) R k N Z)
    (q : FineFamily (normalizedLaw Q) u Δ m)
    (hq : ∀ h y l, (q h y).p l = view Δ m (h+2) y ((channel Δ H)^[l] P))
    (ht : Tendsto (fun i => (a i).depth) atTop atTop)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, ∀ w, ∀ hw : w ∈ Z, ∀ hn : w ∉ box N,
      Agrees (a i) H w P Δ (hd _ hw hn).image (sample hν S m L (j i)))
    (hx : ∀ᶠ i in atTop, FineTests hν S m L Δ hd q (a i).depth (ε i) (j i))
    (h : ℕ) :
    Experiment.Reading.External hν S Q m L a H (finer Δ m (h+2) hd u)
      ((shrink Δ m)^[h+2]) (rawSites m (Z ∪ box N) h) N h (fun i => j i-(h+1)) := by
  intro X _ ρ _ π G hr z hz hn v x
  have hu := (Finset.mem_union.mp (Experiment.Reading.root_of_member hz)).resolve_right hn
  refine outer_vanish hν hS hp hQ hc hm hΔ hg hj hd hu hn v (q h _) (hq h _) ht he
    (hs.mono fun i hi => hi _ hu hn) ?_ hr x
  filter_upwards [hx,ht.eventually (eventually_ge_atTop (h+1))] with i hi hk
  exact hi h (Finset.mem_range.mpr hk) z hz hu hn v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
