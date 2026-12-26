module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation

/-! Simultaneous rotation of both complex spin coordinates and both central Gaussian coordinates. The local Brownian coordinates are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

def swing (θ : ℝ) (σ : V → Spin N) : V → Spin N :=
  LayerBridge.Capacity.turn G.a G.c (fun _ => 1) θ
    (LayerBridge.Capacity.turn G.b G.d (fun _ => 1) θ σ)

def centers (θ : ℝ) (C : Center E → ℂ) (l : Center E) : ℂ :=
  if l.2 then
    (cos θ : ℂ) * C (l.1,true) - (sin θ : ℂ) * C (l.1,false)
  else
    (sin θ : ℂ) * C (l.1,true) + (cos θ : ℂ) * C (l.1,false)

def turn (θ : ℝ) (q : Base N V E) : Base N V E :=
  (swing G θ q.1,centers θ q.2)

def world (θ : ℝ) (ω : World N V E m) : World N V E m :=
  (turn G θ ω.1,ω.2)

def snapshot (θ : ℝ) (x : Snapshot N V E) : Snapshot N V E :=
  (turn G θ x.1,x.2)

theorem now_world (θ : ℝ) (ω : World N V E m) (j : ℕ) :
    now (world G θ ω) j = snapshot G θ (now ω j) := rfl

theorem C_true (θ : ℝ) (q : Base N V E) (e : E) :
    (turn G θ q).2 (e,true) =
      (cos θ : ℂ) * q.2 (e,true) - (sin θ : ℂ) * q.2 (e,false) := rfl

theorem C_false (θ : ℝ) (q : Base N V E) (e : E) :
    (turn G θ q).2 (e,false) =
      (sin θ : ℂ) * q.2 (e,true) + (cos θ : ℂ) * q.2 (e,false) := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end
