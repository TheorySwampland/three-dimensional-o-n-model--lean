module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Mirror
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At each new ring the enclosing prediction pays for the full product of the already estimated child branches. -/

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

set_option maxHeartbeats 1800000 in
theorem step (hs : Separated t₀ a S) (he : p.Smaller a S)
    (h : Tame (a j).pos (a j).size f k) (hb : ∀ i ∈ S, (a i).Below t₀ (a j))
    (hx : Survey μ e₀ a (insert j S) f X) :
    p.source.predicted ((a j).pivot f k) (h.terminal p.wide.le) (X j * ∏ i ∈ S, X i)
      (q₀^(S.card+1)/p.K) := by
  let hroot (i : ↥I₀) := hb i.val (root_mem i.property)
  let z (i : ↥I₀) := h.smaller ((hroot i).subset p.wide.le) (a i.val).live
    (by linarith only [(hroot i).size p.wide.le,(a i.val).live])
  have hv : h.support.val < (h.mirrorRadius n).val :=
    h.support_lt.trans_le ((h.base_in n).trans (half_le_self (h.mirrorRadius n).property.le))
  have hr := he.collect (hx.mono (subset_insert j S)) z
  have hf := (hx.visible j (mem_insert_self ..)).mono h.image_band
  have hi (i : ↥I₀) := Tame.child_center p.wide.le (hroot i)
  have hp (i l : ↥I₀) (hne : i ≠ l) :=
    h.apart p.wide.le (hi i) (hi l)
      (hs.apart p.wide.le i.property l.property (Subtype.val_injective.ne hne))
  have hw := h.buffer n p.wide
  have hm := p.mirror hs he h hb hx
  let u (i : ↥I₀) := q₀^(J₀ i.val).card/p.K
  have hl : p.source.predicted ((a j).pivot f k) (h.terminal p.wide.le)
      (X j * ∏ i : ↥I₀, ∏ l ∈ J₀ i.val, X l)
      (p.B * (t₀^(-(p.p:ℝ)) + 2*p.δ) * (p.K^Fintype.card ↥I₀ * ∏ i, u i)) := by
    refine p.transfer hr hv hf (hx.range _ (mem_insert_self ..)) hp
      (fun i => h.child_inside n (hroot i)) _ t₀ p.wide.le hw.1 hw.2 p.δ ?_ ?_
    · rw [hs.pay p.wide.le q₀ p.positive]
      exact mul_pos p.pos (pow_pos (saving_pos n D) _)
    rw [hs.pay p.wide.le q₀ p.positive,hs.multiply p.wide.le X]
    exact hm
  unfold u at hl
  rw [hs.pay p.wide.le q₀ p.positive,hs.multiply p.wide.le X] at hl
  exact hl.mono fun _ hh => hh.trans (p.expense _)

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
