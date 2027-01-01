module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Limit

/-! Use the actual stationary branch at the base to supply all signed color comparisons on the observed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw


open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Period.Magnetic
open Slot (Mass)
open Acceleration
open Experiment
variable {A Θ : Type} [Fintype A] [Fintype Θ] {ρ : Group3 →* Equiv.Perm A}
    {σ ε T : ℝ} {m k : ℕ}
    {S : Letter.Period.Magnetic.Report.Step X.F u Δ σ m (A × Recovery.Letter.Tag.Bits) Θ}
    {Y : A × Recovery.Letter.Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Recovery.Letter.Tag.Bits → Mass X.F u}
local notation "B₀" => A × Recovery.Letter.Tag.Bits

include J in
theorem base_colors (hθ : θ.val ≤ 1/10) (hg : Calibration.High.Supply.Gap σ Q Δ d)
    (a : ℝ) (he : S.η = θ) (hm : S.mark = Tag.mark)
    (hop : S.op = (X.atWidth θ hθ).replacement hg sp k)
    (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (hs : Calibration.Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y
      (Letter.Period.Magnetic.Recovery.Local.Start.initial (X.atWidth θ hθ).h X.c a Δ) U)
    (hw : Spatial.Rotates (bits ρ) S.weights) (hε : 0 < ε) (hT : 0 < T)
    (hy : ‖U (X.atWidth θ hθ).base‖ ≤ T)
    (ht : ε ≤ |((X.atWidth θ hθ).replacement hg sp k).scalar (Tag.mark (A := A))
      (X.atWidth θ hθ).base (U (X.atWidth θ hθ).base)|) (j n l : ℕ) :
    let V := X.atWidth θ hθ
    let R := V.replacement hg sp k
    let y := Acceleration.Menu.fixed R Tag.mark hg.positive hε hT (U V.base) hy ht
    Spins θ (y.vector j n 0 l) := by
  intro V R y
  have hc : Compresses θ y.R y.R.base :=
    (at_base sp e V t (J.ends.trans t.book_ends)).compress hg k
  have hh := (Spatial.fixed_along V.h X.c a he hu hs hw hm X.o
    (by rw [hop]; rfl)).self_of_nhds
  rw [hop] at hh
  exact spin_vector (Price.natural y rfl ρ) hc
    (spin_leg V.h X.c X.o rfl) 0 (hh hc) j n l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
