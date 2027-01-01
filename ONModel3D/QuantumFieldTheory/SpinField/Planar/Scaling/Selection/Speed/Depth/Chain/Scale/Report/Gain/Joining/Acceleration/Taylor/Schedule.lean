module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Atlas

/-! The input family is allowed to vary with the physical
parameter. Uniformity is required only for the expansion of
its local activation kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

open Taylor (evaluate)
variable (hq : 1 ≤ q)


structure Schedule {F : Frame κ} (o : Program F r H δ η θ C) where
  scale : ℝ
  piece : ∀ _i : Inputs o, ∀ X, Connected H X →
    ℕ → Start.Insertion F (r*(1/2+δ)) r X η θ o.base.bound
  track : ∀ᶠ t in 𝓝 (0:ℝ), ‖scale*t‖ < 1 ∧ ∀ i X h,
    Taylor.Tracks (piece i X h) ((o.path i t).insertion X h) (scale*t)

namespace Schedule

variable (s₀ : Schedule o)

def terms (i : Inputs o) (k : ℕ) (X : Finset Site) :
    FormalMultilinearSeries ℝ (ℝ × Input) (Space X₀.F u r X) := fun n =>
  if h : Connected H X then
    (Bundle.extend X₀.F r g.room X).compContinuousMultilinearMap
      (Taylor.pieces (source X₀ z g) (s₀.piece i X h) k n)
  else 0

theorem order (i : Inputs o) (k : ℕ) (X : Finset Site) (l : ℕ) (hl : l < X.card) :
    terms X₀ z g o s₀ i k X l = 0 := by
  unfold terms
  split
  · rw [Taylor.pieces,ite_eq_right (not_le.mpr hl)]
    exact ContinuousMultilinearMap.ext (fun _ => map_zero (Bundle.extend X₀.F r g.room X))
  rfl

theorem zero (i : Inputs o) (k : ℕ) (X : Finset Site) :
    terms X₀ z g o s₀ i k X 0 = 0 := by
  by_cases hx : Connected H X
  · exact order X₀ z g o s₀ i k X 0 (Finset.card_pos.mpr hx.1)
  rw [terms,dite_eq_right hx]

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
