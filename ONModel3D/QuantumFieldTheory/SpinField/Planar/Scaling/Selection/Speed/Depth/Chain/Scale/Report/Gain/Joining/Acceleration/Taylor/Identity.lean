module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Expansion

/-! At a genuine center the sum over the additional variable
recovers the coefficient of the ordinary moving recipe. -/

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

namespace Schedule

variable (s₀ : Schedule o)

local notation "R" => Taylor.price o.base.bound η θ


variable {t : ℝ} {i₀ : Inputs o}

def At (i : Inputs o) (t : ℝ) : Prop := ∀ X h,
  Taylor.Tracks (s₀.piece i X h) ((o.path i t).insertion X h) (s₀.scale*t)

theorem identity (ht : ‖s₀.scale*t‖ < 1) (ha : At X₀ o s₀ i₀ t)
    (l : ℕ) (v : Input) (X : Finset Site)
    (y : Sheet ℕ (Space X₀.F u r X))
    (hy : ∀ k, y k = terms X₀ z g o s₀ i₀ k X l (fun _ => (t,v))) :
    evaluate _ (s₀.scale*t) y =
      (beginData X₀ z g (o.path i₀ t)).terms X l (fun _ => (t,v)) := by
  rw [Bundle.StartData.terms]
  by_cases hX : Connected H X
  · rw [dite_eq_left (show (beginData X₀ z g (o.path i₀ t)).keep X from hX)]
    let Y := (Taylor.recipe
      (fun k => (s₀.piece i₀ X hX k).recipe (source X₀ z g))).series l (fun _ => (t,v))
    let Z := if X.card ≤ l then Y else 0
    have hz (k : ℕ) : Z k =
        Taylor.pieces (source X₀ z g) (s₀.piece i₀ X hX) k l (fun _ => (t,v)) := by
      unfold Z Taylor.pieces
      split <;> rfl
    have he : y = Bundle.repeatAlong id (Bundle.extend X₀.F r g.room X) Z := by
      apply lp.ext
      funext k
      rw [hy,terms,dite_eq_left hX,Bundle.repeat_apply,id_eq,hz]
      rfl
    rw [he,Taylor.map_eval ht,Taylor.pieces_eval (source X₀ z g) (o.bound i₀ t)
      ht (ha X hX) l t v Z hz]
    rfl
  rw [dite_eq_right (show ¬ (beginData X₀ z g (o.path i₀ t)).keep X from hX)]
  have he : y = 0 := by
    apply lp.ext
    funext k
    rw [hy,terms,dite_eq_right hX]
    rfl
  rw [he,map_zero]
  rfl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
