module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Lowest

/-! Convergence of one requested fine-site probability, without changing the lattice realization or using the tilted law for the coupling. -/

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

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2}

theorem outer_vanish (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hg : 0 < Uniqueness.Rank.Radial.Wall.Read.gain Q)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hd : Outer (normalizedLaw Q) R k N Z)
    (hz : ancestor m (h+1) z ∈ Z) (hn : ancestor m (h+1) z ∉ box N) (v : ↥(box m))
    (q : Sequence (normalizedLaw Q) (evaluation (view Δ m (h+2) (child m z v) u) tests))
    (hq : ∀ l, q.p l = view Δ m (h+2) (child m z v) ((channel Δ H)^[l] P))
    (ht : Tendsto (fun i => (a i).depth) atTop atTop)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hs : ∀ᶠ i in atTop, Agrees (a i) H (ancestor m (h+1) z) P Δ
      (hd _ hz hn).image (sample hν S m L (j i)))
    (hx : ∀ᶠ i in atTop, Checked ν.toMeasure (sample hν S m L (j i)) (shrink Δ m)
      q (fineCell (hd _ hz hn) u Δ m (h+2) (child m z v)) ((a i).depth-h) (ε i))
    (hr : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => sample hν S m L (j i-(h+1)))) (x : A) :
    Vanishes ρ (fun i ξ => ((a i).rawReader H (h+1) (π i ξ) (child m z v)).mass x -
      ((finer Δ m (h+2) hd u).read ((shrink Δ m)^[h+2] (G ξ)) (child m z v)).mass x) := by
  have hh := retreat hν hS hp hQ hc hm hΔ hg hj (h+1) hr
  have hu : Tendsto (fun i => (a i).depth-h) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (b+h))] with i hi
    omega
  have hv := diagonal (L := fun i σ => (a i).rawReader H (h+1) σ (child m z v)) hu he hx (by
    filter_upwards [hs,ht.eventually (eventually_ge_atTop (h+1))] with i hi hk σ
    rw [hi.fine hk v σ,Sequence.read,hq]
    rfl)
  have ha := hv.vanishes hh (Experiment.Reading.preserving hΔ m) (pulls_shrink Δ m)
    (fun i y => (a i).raw_measurable H _ _ _) x
  have hi : ancestor m (h+2) (child m z v) ∈ Z := by rwa [ancestor_child]
  have hi' : ancestor m (h+2) (child m z v) ∉ box N := by rwa [ancestor_child]
  simp only [finer_outside hd hi hi',Function.iterate_succ_apply' (shrink Δ m) (h+1)]
  have hcell : hd _ hi hi' = hd _ hz hn := by
    have haux (y y' : Site) (hy : y ∈ Z) (hy' : y' ∈ Z) (hu : y ∉ box N) (hu' : y' ∉ box N)
        (e : y = y') : hd y hy hu = hd y' hy' hu' := by
      subst y'
      rfl
    exact haux _ _ _ _ _ _ (ancestor_child ..)
  simp only [hcell]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
