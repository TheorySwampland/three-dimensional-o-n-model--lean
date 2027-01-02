module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Step
import Mathlib.Tactic.Linarith

/-! The bound holds for every finite subfamily of a separated array. The number of labels is the induction variable. -/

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

theorem earned (hs : Separated t₀ a S) : p.Earned a S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi hb f k h X hx
    have her : Separated t₀ a (S.erase i) := hs.subset (erase_subset ..)
    have hl : p.Smaller a (S.erase i) :=
      fun T hT => ih T (Finset.ssubset_of_subset_of_ssubset hT (erase_ssubset hi)) (her.subset hT)
    have hm (j) (hj : j ∈ S.erase i) := hb j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    have hh := p.step her hl h hm (by rw [insert_erase hi]; exact hx : Survey μ e₀ a
      (insert i (S.erase i)) f X)
    rw [card_erase_add_one hi,Finset.mul_prod_erase _ X hi] at hh
    refine ⟨h.support_terminal p.wide.le,hx.aggregate p.wide.le ?_ h,hx.unit,hh⟩
    intro j hj
    rcases eq_or_ne j i with rfl|hji
    · exact Or.inl rfl
    · exact Or.inr (hb j hj hji)

include p in
theorem estimate (hs : Separated t₀ a S) (hx : Survey μ e₀ a S id X) :
    (∫ ω, ∏ i ∈ S, X i ω ∂m₀) ≤ q₀^S.card :=
  p.integral hs (fun _ hT => p.earned (hs.subset hT)) hx

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
