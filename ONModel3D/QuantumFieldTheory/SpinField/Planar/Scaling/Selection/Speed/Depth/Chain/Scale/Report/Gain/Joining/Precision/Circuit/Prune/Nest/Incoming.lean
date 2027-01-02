module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Branch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The same subtree is used once on each side of the inversion. Taking the square root leaves the full probability exponent at every nesting depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter Finset
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Thermal.Bond.Single (field reciprocalScale)
open Shield.Cascade
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {s : Radial.System Q Δ}
    {ι : Type} {a : ι → Ring} {S T : Finset ι} {i j : ι}
    {b : Ring} {f : Point 2 → Point 2} {k : Point 2 → ℝ}
    {X Y : ι → Field 2 → ℝ}
local notation "ρ" => QFTInfra.Foundation.radius (d := 2)
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "t₀" => dyadic n
local notation "e₀" => rarity n
local notation "q₀" => saving n D

namespace Plan

variable (p : Plan s D n)

local notation "I₀" => roots (dyadic n) a S
local notation "J₀" => branch (dyadic n) a S

set_option maxHeartbeats 1400000 in
theorem incoming_norm (hs : Separated t₀ a S) (he : p.Smaller a S)
    (h : Tame b.pos b.size f k) (hb : ∀ i ∈ S, (a i).Below t₀ b)
    (hx : Survey μ e₀ a S f X) :
    ‖(hx.load h p.wide.le hb).read s‖ ≤ q₀^S.card := by
  obtain ⟨Y,hy,hd⟩ := hx.reflect s h p.wide.le hb
  have hm := hx.normalize s h
  let hroot (i : ↥I₀) := hb i.val (root_mem i.property)
  let j (i : ↥I₀) := h.incoming p.wide.le (hroot i)
  let l (i : ↥I₀) := h.returning p.wide.le (hroot i)
  have h₀ (i : ↥I₀) : (a i.val).pos ∈ patch b.pos b.size :=
    Tame.child_center p.wide.le (hroot i)
  have ha (i j : ↥I₀) (hne : i ≠ j) : (a i.val).Apart t₀ (a j.val) :=
    hs.apart p.wide.le i.property j.property (Subtype.val_injective.ne hne)
  have hr := p.paired (he.collect hm j) (he.collect hy l)
    (fun i j hij => h.visual.apart p.wide.le (h₀ i) (h₀ j) (ha i j hij))
    (fun i j hij => h.reflected_apart p.wide.le (hroot i) (hroot j) (ha i j hij))
    (fun i j => h.mixed_apart p.wide.le (hroot i) (hroot j))
  apply le_of_sq_le_sq _ (pow_pos (saving_pos n D) S.card).le
  rw [hx.measured_square s h p.wide.le hb hy hd]
  rw [hs.pay p.wide.le q₀ p.positive,hs.multiply p.wide.le Y,
    hs.multiply p.wide.le (fun i => h.aim Δ (X i))] at hr
  exact hr

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
