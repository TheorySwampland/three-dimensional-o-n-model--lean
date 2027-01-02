module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Unit

/-! The physical witness reads every corrected finite-word insertion as the same original microscopic marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Finset Filter Acceleration Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Precision.Chart.Child (word)
open Precision.Seed.Bare.Rooted (Witness)
open Scaling.Selection.Letter.Period.Magnetic.Report (vacuum colors Grading)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Substitute)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u H δ C T σ : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m ℓ j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}

local notation "r₀" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "E₀" => Space X₀.F (r₀/2) r₀ {0}

variable (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)
    (D : Grading X₀.F m)
    (hv : (Slot.scale X₀.F ℓ).val/2 < 1/2)
    (hY : ∑ a, s.input b a = vacuum X₀.F u θ)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F
      (Flow.value X₀.F.cost X₀.F.period_pos X₀.o θ.width))

local notation "raw₀" => Precision.Chart.Child.word ℓ D h.upper h.fit.one θ (s.input b)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Record
open Reference (entries)
open UniqueCFT.Report (Law)

variable [MeasurableSpace A] [Nonempty A] [MeasurableSingletonClass A]
    {Z I : Type} {u₁ : ℝ} (hl : (Slot.scale X₀.F ℓ).val/2 ≤ u₁)
    (T₀ : Tilt (Word A m)) (z₀ : Z) (R : Word A m → low Q Δ p)
    {R₀ : Reading (Label.State I Z X₀.F u₁ (Slot.scale X₀.F ℓ).val T₀.zone)}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => Acceleration.Support.Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}) ℝ}
    {U : A → Acceleration.Support.Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}} {K : Word A m → Law A} {τ : ℝ}
    {curve : ℝ → Table.Map X₀.F.Tone}

include hi hY in
theorem physical_observation (hX : T₀.zone ⊆ box M)
    (ho : Precision.Probe.Direct θ h.fit.one X₀.o ℓ hv M O)
    (he : Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
      X₀ K raw₀ O U T₀ τ)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hu : u₁ ≤ r₀*(1/2+δ))
    (hr : R₀ θ 0 = Arc.unmarked g.protect (hu.trans (g.room.trans (g.small.le.trans (by norm_num))))
      r₀ T₀.zone I Z η X₀.o curve θ 0) :
    Observes T₀ (restrict (columns z g raw₀ R) hl) z₀ R₀ T₀.zone (entries T₀.base T₀.zone) := by
  have hR := Insertion.unmarked_zero hw _ h₀ ha ((X₀.stable η).trans (X₀.stable θ).symm) hr
  exact Insertion.observe ho T₀ (restrict (columns z g raw₀ R) hl) z₀ hi hX hR raw₀ he.1
    (Precision.Chart.Child.word_total ℓ D h.upper h.fit.one θ (s.input b) hY)
    (fun y x => (compatible (z := z) (Q₀ := raw₀) (he := he) y x).same R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
