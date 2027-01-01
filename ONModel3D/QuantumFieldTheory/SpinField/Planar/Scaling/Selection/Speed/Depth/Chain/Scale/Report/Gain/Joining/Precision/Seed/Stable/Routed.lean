module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Concurrent

/-! Restart depths are integer multiples of the given short
period. The physical sampling experiment and the graded hierarchy
use the model on this one channel. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

open Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Support)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (First Provides)
open Network.Flow (Spectrum)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned Comparisons)
open Radial.Magnetic.Actual.Bridge (TracedAdmits)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5120
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

def RoutedTrial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (ε' η' : ℝ) (a₀ : ℕ) (σ : ℝ) : Prop :=
    ∃ η ∈ Set.Ioc (0:ℝ) η',
    0 < σ ∧ dimension p Q + 4*σ < 3/2 ∧
    low Q (dimension p Q) (dimension p Q+4*σ) = low Q (dimension p Q) (dimension p Q) ∧
    ∃ (c : Spacing) (ψ : RealTest) (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ),
      (joint hν S p Q c).NeBot ∧ Invariant ψ ∧
    let Δ := Equator.Law.dimension p Q
    let s := of_measured hν hS hp hw hQ
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ Radial.Magnetic.Word.Magnet.Frequency ν ψ e ξ ∧
    ε ∈ Set.Ioc (0:ℝ) ε' ∧ ε ≤ η ∧ TracedAdmits ν ε η ∧
    ∃ ε₀ δ₀ : ℝ, ε ≤ ε₀ ∧ η ≤ δ₀ ∧
    (∀ᶠ j in atTop, Comparisons hν hS p Q Δ (tri j) ε₀ δ₀) ∧
    Adapted f R ρ ∧ HarmonicStart R ∧
    let s₀ := start s c ψ e ξ
    let T := reader h ψ ξ
    ∃ hs₀ : 0 < s₀, Cell (bits ρ) (rebase Q c T) ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ U : ℝ → Reader (A × Tag.Bits),
    let a := radius s₀ κ δ
    let V := fun y => rebase Q c (U y)
    ∃ hU : Segment (bits ρ) T (T.law 0) s₀ κ δ a U,
    (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (V y) ∧ coefficient s (V y) = y) ∧
    ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α ∈ Set.Ioc (0:ℝ) (1/2), ∀ γ ∈ Set.Ioc (0:ℝ) γ₀,
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      let aux := Evidence hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D η σ
      (∀ᶠ j in atTop, let m := tri j
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        aux m ∧ Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
        ∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y))) ∧
      ∃ S₀ : Support ψ f g D, ∀ᶠ k in atTop, 0 < k ∧
        let w := a₀*k
        let m := tri w
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        width m = (3^a₀)^k ∧ aux m ∧ Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
        (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y))) ∧
        ∃ (v : Model Q Δ m (A × Tag.Bits)) (z : Stationary v)
          (hv : Witness hν S p c h ψ ξ τ g t D ρ v)
          (hp₀ : 0 < entry v.system v.W 0 0) (W : Fields z.coordinates (Δ+2*σ)),
          Available z.setup ∧ Radial.Magnetic.Word.Survey.Verified v ∧ W.seed.Cubic ∧
          W.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ ∧
          Provides (Spectrum.measured hν hS hp hw hQ) S₀ (rebase Q c T)
            (sub_pos.mpr (hU.small.trans_lt (half_lt_self hs₀)))
            hν S p c h ξ τ t ρ σ z W aux ∧
          ∃ r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
            Chain.Scale.Report.Gain.Joining.Experiment.Assembled hν S p c v (reader h ψ ξ)
              (Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D) z.coordinates.detector ε η r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
