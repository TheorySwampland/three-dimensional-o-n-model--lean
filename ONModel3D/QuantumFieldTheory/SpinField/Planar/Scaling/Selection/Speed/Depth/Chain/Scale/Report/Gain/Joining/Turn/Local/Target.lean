module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Branch

/-! The weighted coordinate at the origin fixes the tilt on every site of the unrestricted trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (tilt Inputs Program)
open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted
open Acceleration.Menu (Column Signal)

variable {κ : Type} {η θ : Wide} {r u C : ℝ} {n : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable {K : ℝ}
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → (low Q Δ p) →L[ℝ] (Space X₀.F (r/2) r {0})) (U : A → (Space X₀.F (r/2) r {0})) (W : ℝ → A → (Space X₀.F (r/2) r {0})) (K₁ K₂ α : ℝ)

local notation "L" => allowance θ (K₁+K₂)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {o : Program X₀.F r H δ η θ C}
    (Y : Panel X₀ z g o hp curve M P D)


variable {X₀ z g hp I curve J U W K₁ K₂ α Y} {t : ℝ} {i₀ : Inputs o}

theorem TaggedAt.target
    (h : TaggedAt X₀ z g hp I curve J U W K₁ K₂ α Y i₀ t)
    (ht : (t:ℂ) ∈ Metric.ball (0:ℂ) Y.disk) (x : Site) (w : Word A m) :
    (tilt X₀ z (Y.vector full t (i₀,none)) x w:ℂ) = 1 + Y.target i₀ w t := by
  have hv : Y.target i₀ w t = (z.Y.probe w (Y.vector full t (i₀,none) 0):ℂ) :=
    Acceleration.Order.real_tilt Y.branch ht (i₀,none) full (Atlas.probe (z := z) 0 w)
  refine (congrArg Complex.ofReal (h.2.2.2.1 x w)).trans ?_
  exact (Complex.ofReal_add 1 _).trans (congrArg₂ (· + ·) Complex.ofReal_one hv.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
