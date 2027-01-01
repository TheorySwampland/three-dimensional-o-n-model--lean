module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Replace

/-! Every coordinate of the measured product sees the same value after correction. In particular the original full-word observations and private channels are retained. -/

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
open Shield.Zoom (Columns)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open UniqueCFT.Report (Law)
open Precision.Seed.Bare.Rooted (Witness)

variable [MeasurableSpace A] {W : Finset Site} {K : Word A m → Law A}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥W => Space X₀.F (r/2) r {0}) ℝ}
    {U : A → Space X₀.F (r/2) r {0}} {Z : Tilt (Word A m)} {t : ℝ}
    (he : Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k) X₀ K Q₀ O U Z t)

variable (z)
include he

theorem compatible (y : ↥W → Space X₀.F (r/2) r {0}) (x : ↥W) :
    Compatible z.Y.probe z.source Q₀ (O.toContinuousLinearMap y x) :=
  z.test _ _ (he.2.2 y x)

theorem observed :
    Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k) X₀ K
      (adjusted z.Y.probe z.source Q₀ R) O U Z t := by
  have hh := fun y x => (compatible (z := z) (Q₀ := Q₀) (he := he) y x).same R
  refine ⟨fun w => ?_,fun y x a => ?_,fun y x d => ?_⟩
  · refine Eq.trans ?_ (he.1 w)
    exact Precision.Chart.replace_all O _ _ (fun y x => hh y x _)
  · rw [he.2.1 y x a,Precision.Lift.push,Precision.Lift.push,map_sum,map_sum]
    exact sum_congr rfl (fun w _ => by rw [map_smul,map_smul,hh])
  simp only [hh]
  exact he.2.2 y x d

theorem total (y : ↥W → Space X₀.F (r/2) r {0}) (x : ↥W) :
    O.toContinuousLinearMap y x (∑ w, adjusted z.Y.probe z.source Q₀ R w) =
      O.toContinuousLinearMap y x (∑ w, Q₀ w) :=
  (compatible (z := z) (Q₀ := Q₀) (he := he) y x).total R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
