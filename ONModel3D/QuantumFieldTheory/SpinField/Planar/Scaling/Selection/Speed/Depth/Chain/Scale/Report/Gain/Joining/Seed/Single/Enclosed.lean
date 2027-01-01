module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Block
import Mathlib.Tactic.Linarith

/-! The enlarged query contains the full observable even on the
innermost guaranteed part of a legal cut. No restriction is placed
on invisible higher atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Raw (Draw Weight Evidence)
open Recovery.Letter (Word)
open Joining.Experiment.Layout (coercePattern coerce_measurable)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

local notation "X₀" => Draw L.region (L.State B U)
local notation "X₁" => Draw (Layout.region L₁) (Layout.State L₁ B U)
local notation "point₁" => point (L₁) ℓ (k+1)
variable {b : U → B}


variable {f : (Draw (Layout.region (L.grow (k+1))) (Layout.State (L.grow (k+1)) B U)) → ℝ}

theorem in_radius {x : Space} (hx : dist (point₁ (source (up u).val)) x ≤ 2*R) :
    dist (point₁ (source (up u).val)) x ≤ ((8*R:ℕ):ℝ)*size m ℓ (k+1) (k+1) := by
  rw [size_self,mul_one,Nat.cast_mul]
  exact hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

theorem Nearby.support (h : Nearby u f)
    (g₁ : Scene (L₁) ℓ (k+1) v (8*R) o σ₁) (d : ℕ) (mask₁ : Issue (L₁) n → Prop)
    (x y : X₁) (he : (Layer.total ((L₁).letter B U) (g₁.dossier d mask₁ (up u)).raw
      (g₁.dossier d mask₁ (up u)).tree).same x y) :
    f x = f y :=
  h x y (fun j hj => he.1 j (g₁.spin (up u).property (in_radius hj)))
    (fun _ hl hj => he.2 _ (g₁.node (up u).property hl.le (in_radius hj)))

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (History.Stage (Word B m × U))}

theorem Nearby.enclosed
    {mask₁ : Issue (L₁) s.length → Prop}
    {u : Query L s.length (w) 0 v R o}
    {D : Frontier.Layout (Query (L₁) s.length ℓ (k+1) v (8*R) o)}
    {use : Query (L₁) s.length ℓ (k+1) v (8*R) o → Prop}
    {ν : Query (L₁) s.length ℓ (k+1) v (8*R) o → Weight (L₁).region ((L₁).State B U)}
    (h : Nearby u f)
    (a : Spot.Repeat (g₁.dossier d mask₁) σ₁ b ((g₁.mesh mask₁).middle use (up u)) D
      ((g₁.mesh mask₁).limit (up u)) (11*(g₁.mesh mask₁).width (up u)/30) (up u) ν)
    (hs : a.position.spin = loc m ℓ (k+1))
    (ha : ∀ i, (L₁).level i = k+1 → a.position.cell i = point₁ i) :
    Spot.Enclosed a f := by
  have hu : 2*(R:ℝ) ≤ 11*(g₁.mesh mask₁).width (up u)/30 := by
    change _ ≤ 11*(((8*R:ℕ):ℝ)*size m ℓ (k+1) (k+1))/30
    rw [size_self,mul_one]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) R]
  refine Spot.enclosed a fun x y hx hy => h x y (fun i hi => hx i ?_) (fun i hl hi => hy i ?_)
  · rw [hs]
    exact hi.trans hu
  rw [ha i hl]
  exact hi.trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
