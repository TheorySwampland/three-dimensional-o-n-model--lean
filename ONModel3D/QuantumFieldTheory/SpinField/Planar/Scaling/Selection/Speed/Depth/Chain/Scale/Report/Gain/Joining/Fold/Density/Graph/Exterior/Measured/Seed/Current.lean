module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Seed.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Recent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Identify the full finite arm contraction with a shifted measured reader. The original point factors and all centered current terms are contracted on the same signed law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Network.Flow Finset
open WordJet (Direction testNorm)
open Flow.Mark (Book Space Leg token placeLeg)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix Topology

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n j s d k : ℕ} {F : Frame κ} {t : F.Tone} {b : Book κ} {g q : Sphere} {z : Point 2}
    {K : Reference.Channel (width m) A} {S : Finset Site} {w : Multiset Leg}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {x y : X} {c : Site} {r : Spacing}
open Reconcile.Endpoint (measured)
open Relay.Layout (Readout)
open Relay.Era (recent arm)
open Relay.Era.Middle (Segment remove)
open PowerSeries (coeff)

variable [DecidableEq κ] {J B d₀ l N : ℕ} {R ρ : Spacing} {v : ℤ} {ε : ℝ}
    (a : Segment F d₀ j J l v)
    (h : Relay.Layout.Context K N J B a.n c R ρ F b ε a.entrance)
    (Q : TreeJet.Model (↥(Relay.Layout.domain m J) → A))
    (f : ℕ → Readout A Direction m N J ρ) (f₀ : ℕ → Readout A ℝ m N J ρ)
    (hb : TreeJet.Baseline U s (-(j:ℤ))) {T : Finset Signal.Mark}

local notation "S₀" => Relay.Layout.domain m J
local notation "Y₀" => Measure.pinned K d mark hb S₀ x c T
local notation "X₀" => Multiset.prod (Multiset.map (token Direction) w)
local notation "O₀" => Limb.place (Input.spin F mark U s j x g S₀) X₀
local notation "V₀" => Limb.joint b t (center t g (Prod.fst q)) a.entrance (a.n-1) j (measured h f) Y₀


set_option maxHeartbeats 1400000 in
theorem current (he : F.ends = b.ends) (hq : q.2.val = F.period^v)
    (hl : 1 ≤ l) (hp : pins F g j w ⊆ T)
    (hs : Input.support (Signal.step F j) g.1 w ⊆ S₀)
    (hd : ∀ i ∈ w, 4*(q.2.val/F.ratio.val) < radius (i.1-q.1))
    (W : ℕ → κ → ℕ → ℝ) (k : ℕ) :
    let L := Gram.localize (Limb.reader Q V₀) (offset t g)
    recent (Relay.Era.arm (h.system Q f f₀) B (remove Q O₀) a.n) W l k =
      recent (fun i z u => coeff u (L (X₀ * Limb.current b F L q i z))) W l k := by
  intro L
  have hv := matching (b := b) (t := t) (g := g) (z := q.1) (r := a.entrance)
    (n := a.n-1) (j := j) (measured h f) Y₀
  have hm := Limb.mounted_to h Q f f₀ he (a.signed hq) hv (by omega)
  have hx := hm.recent he a.keep X₀ W k
  have hd' : ∀ i ∈ w,
      4*(Signal.step F j * Relay.Layout.level F.ratio a.entrance (a.n-1)).val <
        radius (i.1-q.1) := by
    rw [a.smaller hq hl]
    exact hd
  have ho := retained (b := b) (t := t) (x := x) (c := c) (K := K) (d := d)
    (mark := mark) (measured h f) hb hp hs hd'
  rw [ho,h.plan.ratio] at hx
  unfold L
  rw [Gram.reader]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
