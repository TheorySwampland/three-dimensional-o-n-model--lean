module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ClearFrame

/-! With the chosen gap-free frame the same column supplies the seed and the reduced menu, before any choice of program. -/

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

open Slot (scale)
variable {a ℓ j i n l' : ℕ} {C δ D P₁ cost : ℝ}

include J in
theorem setup (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hg : Calibration.High.Supply.Gap σ Q Δ d) (hd : 3 ≤ d)
    (hfree : Price.freeBook sp e c₀) (hem : Price.Embedded sp X)
    (a₀ : ℝ) (he : S.η = θ) (hm : S.mark = Tag.mark)
    (hop : S.op = (X.atWidth θ hθ).replacement hg sp k)
    (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (hs : Calibration.Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y
      (Letter.Period.Magnetic.Recovery.Local.Start.initial (X.atWidth θ hθ).h X.c a₀ Δ) U)
    (hrot : Spatial.Rotates (bits ρ) S.weights) (hε : 0 < ε) (hT : 0 < T)
    (hy : ‖U (X.atWidth θ hθ).base‖ ≤ T)
    (ht : ε ≤ |((X.atWidth θ hθ).replacement hg sp k).scalar (Tag.mark (A := A))
      (X.atWidth θ hθ).base (U (X.atWidth θ hθ).base)|) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let V := X.atWidth θ hθ
    let R := V.replacement hg sp k
    let y := Acceleration.Menu.fixed R Tag.mark hg.positive hε hT (U V.base) hy ht
    let r := (scale X.F ℓ).val
    ∀ (z : Acceleration.Menu.Column X₀ y V.h hw.le r m j i 0 l' C cost)
      (w : Lag.Collar X.F u r (r*δ/10) a),
      Price.Lifted sp X₀ y V.h hw.le z → Reserved X₀ w m n C P₁ D →
      PairedSource sp X₀ z ∧ Prepared X₀ z w n P₁ D := by
  intro X₀ V R y r z w hz hr
  have hper : X.F.period = (β:ℝ) := J.period.trans t.period
  have hc : Price.ClearAt X.F r := Price.free_frame
    (d := Eliminate.averaged sp.system sp.orthogonal e d₀) (δ := Δ)
    (τ := t.frame.ends.unit) hfree (J.ends.trans t.book_ends) hper ℓ
  have hv := base_colors t J hθ hg a₀ he hm hop hu hs hrot hε hT hy ht j i l'
  have hp := paired_source sp X₀ z hz hc hv
  exact ⟨hp,prepare sp e X₀ t (J.ends.trans t.book_ends) z hd hem hp hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
