module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.ChannelRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Stationary

/-! The physical stationary branch and the actual external
product give both one-site equivalences in the measured trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "r" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

open Translation (Tilt)
open Chart.Child (Pass clearance word)
open Letter.Period.Magnetic.Initial.Place (Invariant Substitute)
open Letter.Period.Magnetic.Report (Step colors vacuum)
open Letter.Period.Magnetic.Recovery
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable [MeasurableSpace A] {V : Finset Site} {Z : Tilt (Word A m)} {τ : ℝ}
    {Θ : Type} [Fintype Θ] (S : Step X₀.F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => Space X₀.F
      ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}) ℝ)

include z in
theorem measured (hv : r/2 < 1/2)
    (ht : S.η = θ) (hk : S.weights.Realizes K S.mark S.r)
    (hi : Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos X₀.o θ.width))
    (hY : ∑ a, s.input b a = vacuum X₀.F u θ)
    (he : ∀ w, Exterior X₀.F u w → ∀ a,
      Slot.pairing S.protect S.region.small θ w X₀.o (X₀.F.slice X₀.o θ.width) (s.input b a) =
        Slot.pairing S.protect S.region.small θ w X₀.o (X₀.F.slice X₀.o θ.width)
          (Full.update S K (s.input b) a))
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hb : Substitute h X₀.o s.R)
    (hgap : ∀ d, clearance X₀.F r m j i (X₀.F.ends.inner d))
    (hs : r/(width m:ℝ)*B^k = (Slot.scale X₀.F i).val) (hpos : k ≠ 0)
    (hp : Pass ℓ θ S.protect hv X₀.o O)
    (hm : ∀ x : ↥V → Word A m,
      O (fun i => word ℓ S.grading S.region.small S.protect θ (s.input b) (x i)) =
        Chart.exposed Z τ V x) :
    Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
      X₀ (Meet.Terminal.rule hc 0)
      (word ℓ S.grading S.region.small S.protect θ (s.input b)) O
      (fun a => Shrink.push ℓ S.region.small S.protect θ (s.input b a)) Z τ := by
  refine ⟨hm,?_,?_⟩
  · intro y x a
    exact hp _ _ (fun w hw =>
      Chart.Child.private_test ℓ S (s.input b) θ X₀.o hv hw ht hc hk hY hi he a) y x
  intro y x d
  exact Chart.Child.match_menu ℓ S.grading θ s X₀.o hi hv O h z.size (z.fits d)
    (hgap d) hs hpos hb hY hz hp y x

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
