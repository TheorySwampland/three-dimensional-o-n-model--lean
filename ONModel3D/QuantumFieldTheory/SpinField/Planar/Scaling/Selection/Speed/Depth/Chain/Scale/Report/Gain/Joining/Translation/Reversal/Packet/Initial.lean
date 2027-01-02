module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Packet.Source

/-! Use one control neighborhood for every private stopping mask. The original vector supplies all unoccupied sites and zero supplies the unperturbed trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000



open Finset
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Acceleration.Bundle (Sheet)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open Acceleration.Euclidean (allowance_le allowance_pos seed_radius same_allowance limit_scale beginData seriesAt)
open Shield.Final.Frozen (line)
open Turn.Draw.Local (localSeed view_seed)
open Shield.Frontier.Letter.Activation.Route.Trace.Packet (PreparedSource)
open Reference (Letters)

variable [MeasurableSpace A] (base : Letters (Word A m))
    {u₁ : ℝ} (h₀ : r/2 ≤ u₁)

theorem prepare (hs : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hR : Dual z.Y.probe R) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (c : Inputs o) (W V : Finset Site) (N : ℕ),
      let T₀ := Y.trial base W c (stop N)
      let S₀ := Euclidean.source X₀ z g
      let col := restrict (columns z g Q₀ R) h₀
      PreparedSource T₀ col g S₀ (o.path c t) h₀ (W \ V) (W \ V) t
        (Y.vector (stop N) t (c,some W)) (line q (Y.array (stop N) t (c,some W) 0)) ∧
      PreparedSource T₀ col g S₀ (o.path c t) h₀ ∅ W t 0
        (line q (localSeed X₀ z g o hp.one (c,some W) t 0)) := by
  filter_upwards [trials Y hs ha] with t ht c W V N
  obtain ⟨h₁,h₂⟩ := ht
  refine ⟨⟨fun X hX => outside_inputs Q₀ R Y base c (stop N) h₀ hR h₁ sdiff_subset hX,?_⟩,
    ⟨fun X _ => empty_inputs Q₀ R Y base c (stop N) h₀ X t W,?_⟩⟩
  · intro X hx hX
    obtain ⟨hm,_,he,_⟩ := h₂ c W N X hx (hX.trans sdiff_subset)
    exact ⟨hm,he⟩
  intro X hx hX
  obtain ⟨_,hm,_,he⟩ := h₂ c W N X hx hX
  exact ⟨hm,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
