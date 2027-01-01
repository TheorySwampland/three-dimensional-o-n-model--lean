module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CubicRead
import Mathlib.Tactic.NormNum

/-! At the actual printed base the pole of the physical template forces a full-rank insertion column. -/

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
open scoped Classical Topology Matrix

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
    (hbase : ∀ (η : Flow.Wide) i, constantCoeff (Print.scaled f.frame X η.val i) =
      f.frame.slice (table f.result) η.width i)

include hd hX hbase

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem template (hc : u.seed.Cubic) :
    Spans 0 u n f.result.solution f.result.data := by
  let η : Flow.Wide := ⟨0,le_rfl,zero_le_one⟩
  let h : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3) :=
    f.room (w := η) le_rfl (by norm_num) (show (0:ℝ) ≤ 1/10 by norm_num)
  let p := f.placement (1/3) le_rfl
  let x : (Fin r → ℝ) → Table.Map f.frame.Tone :=
    fun _ => f.frame.slice (table f.result) η.width
  have hx : AnalyticAt ℝ x 0 := analyticAt_const
  have h₀ : x 0 = f.frame.slice (table f.result) η.width := rfl
  have ht (i) : Germ.sample a.drift 0 (fun z => x z i) =
      Profile.reduce a.drift 0 (Print.scaled f.frame X η.val i) :=
    sample _ _ _ (hbase η i)
  exact assemble u n f hd hX h p hc 0 hx h₀ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
