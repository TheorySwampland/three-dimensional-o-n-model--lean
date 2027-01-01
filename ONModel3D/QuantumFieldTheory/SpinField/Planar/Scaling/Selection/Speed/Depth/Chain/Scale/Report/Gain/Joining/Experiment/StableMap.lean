module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealQuery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FitTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.LocalPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Open

/-! Use the measured color rotation at each open slot and the actual spherical query. Two extra placement steps ensure that every slot is strictly open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (realize_turn)
open Mark.Group.Band (covariant_front)
open Mobius.Table (Outside)
open Coordinate (synth)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {a b C z : ℝ} {r β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a b C β n c₀ d₀ z)
    (he : X.F.ends = t.book.ends)
include he

open Filter
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass scale)
open Selection.Letter.Period.Magnetic.Recovery (reprice)
open Selection.Letter.Period.Magnetic.Recovery.Full (Open)
open Calibration.Gap.Column (sharpen shorter open_slot)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [Fintype A] {σ r₀ : ℝ} {θ : Wide} {j i m : ℕ}
    {ε H : ℝ} {ω : Group3 →* Equiv.Perm A}
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

omit he in
theorem opened (p₀ : Flow.Pattern) (hb : Fits X.F u r₀ m j i p₀)
    (hc : Fits X.F u r₀ m j (i+1) p₀) (hd : Fits X.F u r₀ m j (i+2) p₀)
    (z : Fin p₀.size) : Open hd.layout z := by
  have hl : (scale X.F (i+2)).val < (scale X.F (i+1)).val :=
    (shorter X.h (i+1)).trans_lt (mul_lt_of_lt_one_right (scale X.F (i+1)).property
      (X.h.upper.trans (by norm_num)))
  exact ⟨(add_lt_add_right hl _).trans_le (open_slot X.h hb hc z).inside,
    (open_slot X.h hc hd z).apart⟩

theorem stable_map (hd : 3 ≤ d) (s : Signal A X.F u Δ σ)
    (q : Room X.F u θ (X.F.ratio.val^3)) (hw : η.val ≤ θ.val)
    (hs : Size X.F r₀ j i) (hr : ClearAt X.F r₀)
    (hf : ∀ l, Fits X.F u r₀ m j i (X.F.ends.inner l))
    (ho : ∀ l z, Open (hf l).layout z) {k : ℕ}
    (hy : ColorRead X.h X.o (reprice (le_refl u) hw ∘ s.vector j i 0 k)) :
    Stable sp X s q hs hw m 0 k := by
  intro x hx
  change (X.m.Q (changePrice hs X.h hw
    (Acceleration.Menu.graph q r₀ m j i (s.vector j i 0 k) x))).val ∈ _
  rw [reprice_graph X.h q hs hw]
  exact real_query sp e X t he hd (graph_turn (real_invariant sp e X t he hd) hy hf ho hr x hx)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
