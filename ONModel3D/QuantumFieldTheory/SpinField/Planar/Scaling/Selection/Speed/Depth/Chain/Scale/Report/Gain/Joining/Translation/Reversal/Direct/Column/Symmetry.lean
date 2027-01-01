module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Column

/-! The corrected point columns transform by the same word permutation as the measured microscopic inputs. -/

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

open Recovery.Letter.Restart.Symmetry (Group3)
open Network.Eliminate (bandTurn bandTurn_mul bandTurn_apply)
open Carrier.Spin (carryWord)
open Carrier.Tier (carry_mul)
open Turn (Paired)
variable (sp : Flow.Spectrum Q Δ) (ρ : Group3 →* Equiv.Perm A)
    (hz : Turn.Equivariant sp X₀ z ρ)
local notation "τ" => bandTurn sp.system sp.orthogonal

include hz

theorem covariance (hQ : ∀ g w, Paired θ g (Q₀ w) (Q₀ (carryWord ρ g m w)))
    (g : Group3) (x : low Q Δ p) :
    Paired θ g (adjustment z.Y.probe z.source Q₀ x)
      (adjustment z.Y.probe z.source Q₀ (τ g x)) := by
  unfold adjustment
  refine Calibration.Parent.Seed.subtract (hz.source g x) ?_
  intro L B hL hB he
  rw [map_sum,map_sum]
  refine Fintype.sum_equiv (carryWord ρ g m) _ _ (fun w => ?_)
  rw [hz.probe,map_smul,map_smul,hQ g w _ _ hL hB he]

theorem paired (hQ : ∀ g w, Paired θ g (Q₀ w) (Q₀ (carryWord ρ g m w)))
    (g : Group3) (w : Word A m) :
    Paired θ g (adjusted z.Y.probe z.source Q₀ (average R sp ρ) w)
      (adjusted z.Y.probe z.source Q₀ (average R sp ρ) (carryWord ρ g m w)) := by
  rw [adjusted,adjusted,← average_map]
  exact (hQ g w).add (covariance Q₀ sp ρ hz hQ g _)

theorem select (hp : ∀ x, (∀ w, z.Y.probe w x = 0) → x = 0)
    (hQ : ∀ g w, Paired θ g (Q₀ w) (Q₀ (carryWord ρ g m w))) :
    ∃ R : Word A m → low Q Δ p, Dual z.Y.probe R ∧ ∀ g w,
      Paired θ g (adjusted z.Y.probe z.source Q₀ R w)
        (adjusted z.Y.probe z.source Q₀ R (carryWord ρ g m w)) := by
  obtain ⟨R,hR⟩ := dual z.Y.probe hp
  exact ⟨average R sp ρ,average_right R sp ρ hz hR,paired Q₀ R sp ρ hz hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
