module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CubicRead

/-! The printed chart supplies the linked probe and both invariant projections of this template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank

open Critical Reference
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short.Cubic
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Network
open Network.Flow.Mark (panel gram Chain)
open scoped Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (u : Fields a α)


open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period
open Chain.Scale.Cap.Physical (Template)
open Flow.Joint.Change (realArray)
open Flow.Slot (table)
open Flow.Mark (Book Trace)

variable {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {w : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (n : Neutral s)
    (f : Template σ e w y R q (width m) j (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame u.form (D z) = z) (hX : f.book.Printed u.form D f.frame X)

local notation "S₀" => Flow.Invariant.spread σ e w
local notation "P₀" => Flow.Invariant.fold σ e w

include hd hX

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
theorem assemble {η : Flow.Wide} (h : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame (1/3)) (hc : u.seed.Cubic) (M : ℕ)
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = f.frame.slice (table f.result) η.width)
    (ht : ∀ i, Germ.sample a.drift M (fun z => x z i) =
      Profile.reduce a.drift M (Print.scaled f.frame X η.val i)) :
    Spans M u n f.result.solution f.result.data := by
  let Q₀ := Separated.Quotient a.drift M
  let π₀ := Separated.project a.drift M
  have hi := Fields.inverse_jet (F := f.frame) (D := D) M u hd
  have hw := Fields.printed (F := f.frame) (o := table f.result) (D := D) (c := f.book)
    (Y := X) (η := η) (x := x) M u f.result.valid.fit hX hx ht
  have hL := Fields.dilation (J := Q₀) (M := M) (φ := Separated.project a.drift M)
    u (u.projected M) f.frame.ratio
  have hz := probe (L := u.jet M) (B := Fields.dual a M D) (z := π₀ (u.charge M f.frame.ratio.val⁻¹))
    f h p hx h₀ a.drift M a.experiment.zero hi hL hw
  have closed := f.closed (J := Q₀) (L := u.jet M) (D := Fields.dual a M D)
  have hr := closed hi (u.jet_cubic M hc)
  have hf : f.frame.ratio.val^1 = (width m:ℝ)^f.frame.long := by
    rw [f.ratio,f.long,pow_one,Nat.cast_pow]
  have key := Rank.chart (G := f.result.solution) (D := Fields.dual a M D) (η := η)
    (x := x) (q₀ := 1/3)
    M u f.result.data n P₀ S₀ hi h p hx h₀ f.result.valid.paid hf hc
  exact key (c := f.book) (Flow.Invariant.retract σ e w) f.result.fold f.result.spread
    hr.1 hr.2 f.book_ends hw hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
