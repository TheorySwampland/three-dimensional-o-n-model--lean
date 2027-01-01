module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Atlas

/-! The only external check on initial operations concerns
the original insertion kernels on internal supports. -/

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

variable (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r
open Acceleration.Order
variable {W : Set Site} {o' : Operations X₀.F r H δ η θ C}


def Operations.Agree {F : Frame κ} (o o' : Operations F r H δ η θ C) (W : Set Site) :=
  ∀ X : Finset Site, ∀ h : Connected H X, (∀ x ∈ X, x ∈ W) →
    (o.insertion X h).run = (o'.insertion X h).run

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem same_recipe {B₁ B₂ : ℝ} (he : B₁ = B₂)
    {R : Start.Insertion F u r X η θ B₁} {R' : Start.Insertion F u r X η θ B₂}
    (hr : R.run = R'.run) (S : Start.Source F u r θ G) :
    (R.recipe S).series = (R'.recipe S).series := by
  subst B₂
  cases R
  cases R'
  cases hr
  rfl

theorem source_eq (he : o.bound = o'.bound) (ho : o.Agree o' W)
    (hx : ∀ x ∈ X, x ∈ W) (t : ℝ) (v w : Input)
    (hv : (v,w) ∈ points (low Q Δ p) W) (l : ℕ) :
    (beginData X₀ z g o).terms X l (fun _ => (t,v)) =
      (beginData X₀ z g o').terms X l (fun _ => (t,w)) := by
  rw [Bundle.StartData.terms,Bundle.StartData.terms]
  by_cases hc : Connected H X
  · rw [dite_eq_left (show (beginData X₀ z g o).keep X from hc),
      dite_eq_left (show (beginData X₀ z g o').keep X from hc)]
    change Bundle.extend X₀.F r g.room X
        (((o.insertion X hc).recipe (source X₀ z g)).series l (fun _ => (t,v))) =
      Bundle.extend X₀.F r g.room X
        (((o'.insertion X hc).recipe (source X₀ z g)).series l (fun _ => (t,w)))
    rw [same_recipe he (ho X hc hx)]
    exact congrArg _ (initial_eq (source X₀ z g)
      (fun x hx' => congrArg z.source (hv x (hx x hx'))) (o'.insertion X hc) l t)
  rw [dite_eq_right (show ¬ (beginData X₀ z g o).keep X from hc),
    dite_eq_right (show ¬ (beginData X₀ z g o').keep X from hc)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
