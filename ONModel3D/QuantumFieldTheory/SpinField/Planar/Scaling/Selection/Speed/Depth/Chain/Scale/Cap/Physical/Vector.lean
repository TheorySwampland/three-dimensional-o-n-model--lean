module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic.Fixed

/-! The upper detector fixes the real matrix at every cutoff.
The common exterior tests give the change of basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (w : Fields a α)
    {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

open Letter.Period (Neutral)
open Flow.Joint.Change (array realArray localColumn transition)
open Flow.Slot (table)
open Letter.Period.Magnetic.Germ (sample)
open scoped Matrix

variable (n : Neutral s) (f : Template σ e u y R q b j c d) (M : ℕ)

local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "P₀" => realArray a.drift M (Flow.Invariant.fold σ e u)

def Template.cubic : Matrix (Fin r) (Fin r) Q₀ :=
  Short.Cubic.basis (J := Q₀) M w π₀ P₀ (realArray a.drift M f.result.data.project) n f.frame

theorem Template.cubic_fixed :
    (f.cubic w n M).map (Letter.Period.Separated.residue a.experiment.zero) =
      (f.cubic w n 1).map (Letter.Period.Separated.residue a.experiment.zero) :=
  Flow.Joint.Arc.Cubic.fixed M w n 1 (Flow.Invariant.fold σ e u)
    f.result.data.project f.result.valid.fit

variable {l m' : ℕ} {d' : κ → Outside →₀ ℝ} (g : Template σ e u y R q l m' c d')
    {r₀ : ℝ} {v₀ : Flow.Wide} (h : Flow.Slot.Room f.frame r₀ v₀ (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame r₀)

set_option maxHeartbeats 1400000 in
theorem Template.cubic_change {x : (Fin r → ℝ) → Flow.Joint.Space f.frame g.frame}
    (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = Flow.Joint.base f.frame g.frame (table f.result) (table g.result) v₀.val)
    (he : ∀ k : Fin g.frame.ends.count,
      let O := g.frame.topWord k Flow.Frame.unit.2
      ∀ z : Fin r → Q₀, (fun i => sample a.drift M (fun t =>
        Flow.Mark.observe h (table f.result) (Flow.Joint.left ∘ x) O t
          (localColumn f.result.solution h p (Flow.Invariant.spread σ e u)
            ((Flow.Joint.left ∘ x) t) (Pi.single i 1)))) ⬝ᵥ (f.cubic w n M *ᵥ z) =
          Short.Cubic.row (J := Q₀) M w π₀ O ⬝ᵥ (Short.Cubic.embedding (J := Q₀) M w π₀ n *ᵥ z)) :
    array a.drift M (transition f.result g.result h p ∘ x) * f.cubic w n M = g.cubic w n M := by
  rw [Flow.Joint.Change.projection a.drift M f.result g.result h p hx h₀]
  let V (k : Fin g.frame.ends.count) (i : Fin r) := sample a.drift M (fun t =>
    Flow.Mark.observe h (table f.result) (Flow.Joint.left ∘ x)
      (g.frame.topWord k Flow.Frame.unit.2) t (localColumn f.result.solution h p
        (Flow.Invariant.spread σ e u) ((Flow.Joint.left ∘ x) t) (Pi.single i 1)))
  let W (k : Fin g.frame.ends.count) :=
    Short.Cubic.row (J := Q₀) M w π₀ (g.frame.topWord k Flow.Frame.unit.2)
  exact Flow.Joint.Arc.Cubic.project (J := Q₀) (realArray a.drift M g.result.data.project)
    P₀ g.frame.ends.left V W (f.cubic w n M) (Short.Cubic.embedding (J := Q₀) M w π₀ n)
    (fun k z => (he k z).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
