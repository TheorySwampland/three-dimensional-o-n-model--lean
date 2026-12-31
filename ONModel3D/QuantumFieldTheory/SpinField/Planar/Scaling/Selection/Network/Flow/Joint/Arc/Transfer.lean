module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! Pass the velocity of the original neutral coordinates through
the inverse detector Jacobian. The resulting speed is precisely
the marker used in period feedback. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Reference
open Magnetic.Germ (specialize sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Measured Module
open Separated (along speed)
open scoped Matrix

variable {ι A E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Reference.Channel c A} {b : Basis ι ℝ E} {P : Letter.Pattern A → MvPowerSeries ι ℝ}
    {q : Reference.Letters A} {G : ι → MvPowerSeries ι ℝ}
    (a : StationaryCoordinates K b P q G) {M n : ℕ}

theorem marker_speed (hn : n ≤ M) (ψ : QuotientRing ι a.drift M →ₐ[ℝ] RealJet n) :
    (along hn ψ).mapMatrix (a.marker M) *ᵥ speed ψ =
      fun i => euler n (specialize ψ (a.inverse i)) := by
  rw [StationaryCoordinates.marker,StationaryCoordinates.centerFrame,one_mul]
  funext i
  exact (Cotangent.chain ψ a.experiment.zero hn (a.inverse i)).symm

open Reference
variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V}
    {Z I : Fin r → MvPowerSeries (Fin r) ℝ} {X : Family → MvPowerSeries (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    {η β : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1800000 in
theorem Bare.euler (h : Bare s Z I X M W) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hη : 0 < η.val) (hβ : η.val < β.val) (hw : β.val ≤ 1/10)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)
    (ht : ∀ t, sample Z M (fun z => x z t) = reduce Z M (scaled F X η.val t))
    (t : F.Tone) (hn : n ≤ M) (ψ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet n) :
    euler n (specialize ψ (scaled F X β.val t)) = ∑ i, along hn ψ
      (sample Z M (fun z => s.flow η.val β.val (x z) (Pi.single i 1) t)) *
        (((along hn ψ).mapMatrix W) *ᵥ fun j => euler n (specialize ψ (I j))) i := by
  let y := fun i => sample Z M (fun z => s.flow η.val β.val (x z) (Pi.single i 1) t)
  let d := fun i => ∑ j, y j * W j i
  have hd (i) : d i = ∑ j, y j * W j i := rfl
  have hrow (k : ℕ) (hk : k ≤ M) (φ : QuotientRing (Fin r) Z M →ₐ[ℝ] RealJet k)
      (v : Fin r → Jet ℂ k) :
      ∑ i, along hk φ (d i) * v i =
        ∑ j, along hk φ (y j) * ((along hk φ).mapMatrix W *ᵥ v) j :=
    Letter.Period.Mark.row (B := Separated.Quotient Z M) (ι := Fin r) (Y := Jet ℂ k)
      (along hk φ) (u := d) (w := y) (A := W) hd v
  refine (euler_of_dot hz (scaled F X β.val t) d I ?_ hn ψ).trans
    (hrow n hn ψ (fun j => Measured.euler n (specialize ψ (I j))))
  intro k hk φ χ hφ
  exact (h η β hη hβ hw x hx h₀ ht k hk φ χ hφ t).trans
    (hrow k hk φ (fun j => Jet.dot k (specialize χ (I j)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
