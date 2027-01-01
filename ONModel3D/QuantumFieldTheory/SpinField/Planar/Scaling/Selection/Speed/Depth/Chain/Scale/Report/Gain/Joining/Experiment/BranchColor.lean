module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.BaseColors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Compressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealStamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supported

/-! At the real stationary input, recover the required rotation for the two actual compressed vectors. The replacement and all measurements use the same supply. -/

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

open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Report (Step)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Recovery.Letter.Restart.Symmetry (bits)
open Calibration.Symmetry
local notation "A₀" => A × Recovery.Letter.Tag.Bits
local notation "E" => Mass X.F u
variable {Θ : Type} [Fintype Θ] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {K : Reference.Channel (width m) (A × Recovery.Letter.Tag.Bits)}
    {S : Selection.Letter.Period.Magnetic.Report.Step X.F u Δ σ m (A × Recovery.Letter.Tag.Bits) Θ} {Y : (A × Recovery.Letter.Tag.Bits) → Mass X.F u}
    {U : Table.Map X.F.Tone → (A × Recovery.Letter.Tag.Bits) → Mass X.F u}

theorem branch_color (hd : 3 ≤ d) (hg : Supply.Gap σ Q Δ d)
    (ht : Δ+2*σ ≤ 3) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hB : X.F.ratio.val^l = (width m:ℝ)) (hv : Tested Q Δ σ m)
    (a₀ : ℝ) (hη : S.η = η) (hm : S.mark = Recovery.Letter.Tag.mark)
    (hop : S.op = X.replacement hg sp k)
    (hU : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (hs : Calibration.Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y
      (Selection.Letter.Period.Magnetic.Recovery.Local.Start.initial X.h X.c a₀ Δ) U)
    (hK : S.weights.Realizes K S.mark S.r) (hb : Compatible (bits ρ) K)
    (hc : 1 < S.clearance) (hε : 0 < ε) (hH : 0 < H)
    (hy : ‖U X.base‖ ≤ H)
    (h₁ : ε ≤ |(X.replacement hg sp k).scalar (Recovery.Letter.Tag.mark (A := A)) (X.replacement hg sp k).base (U X.base)|)
    {v : ℕ} (hr : v ≠ 0) (j i : ℕ) :
    let s := Acceleration.Menu.fixed (X.replacement hg sp k) (Recovery.Letter.Tag.mark (A := A))
      hg.positive hε hH (U X.base) hy h₁
    ColorRead X.h X.o (s.vector j i 0 v) := by
  intro s
  have hi := real_invariant sp e X t he hd
  have hp := real_preserves sp e X t he
  have hr₀ := substitute X hd sp hg ht he t.invariant hk hl hB hv
  have h₀ : S.op.base = X.base := by rw [hop]; rfl
  obtain ⟨hf,hu⟩ := base_fixed X.c a₀ hη hU hs hK hb hc hm (o := X.o) h₀ hi hp
    (by rw [hop]; exact hr₀)
  rw [h₀] at hf hu
  exact compressed_turn i (natural s rfl ρ) hf hi hp S hop hm hu hr j

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
