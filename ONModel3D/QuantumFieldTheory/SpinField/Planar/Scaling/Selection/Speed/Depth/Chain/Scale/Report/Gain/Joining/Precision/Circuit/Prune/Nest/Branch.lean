module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Partition
import Mathlib.Tactic.Positivity

/-! Package the induction hypothesis on a single rooted subfamily and collect its predictions on the maximal child subfamilies. -/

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

def Earned (p : Plan s D n) (a : ι → Ring) (S : Finset ι) : Prop :=
  ∀ i ∈ S, (∀ j ∈ S, j ≠ i → (a j).Below (dyadic n) (a i)) →
    ∀ {f k} (h : Tame (a i).pos (a i).size f k) {X : ι → Field 2 → ℝ},
      Survey μ (rarity n) a S f X →
      p.source.Read ((a i).pivot f k) h.support (h.terminal p.wide.le)
        (∏ j ∈ S, X j) ((saving n D)^S.card/p.K)

def Smaller (p : Plan s D n) (a : ι → Ring) (S : Finset ι) : Prop :=
  ∀ ⦃T⦄, T ⊆ S → p.Earned a T

local notation "I₀" => roots (dyadic n) a S
local notation "J₀" => branch (dyadic n) a S

theorem Smaller.collect {p : Plan s D n} (he : p.Smaller a S)
    (hx : Survey μ e₀ a S f X)
    (hz : ∀ i : ↥I₀, Tame (a i.val).pos (a i.val).size f k)
    (i : ↥I₀) :
    p.source.Read ((a i.val).pivot f k) (hz i).support ((hz i).terminal p.wide.le)
      (∏ j ∈ J₀ i.val, X j) (q₀^(J₀ i.val).card/p.K) :=
  he (branch_subset _ _ _ i.val) i.val (in_branch i.property)
    (fun _ hj hj' => branch_below hj hj') (hz i)
    (hx.mono (branch_subset _ _ _ i.val))

theorem integral (hs : Separated t₀ a S) (he : p.Smaller a S)
    (hx : Survey μ e₀ a S id X) :
    (∫ ω, ∏ i ∈ S, X i ω ∂m₀) ≤ q₀^S.card := by
  let z (i : ↥I₀) := standard (a i.val).pos (a i.val).live
  have hsep : Pairwise fun i j : ↥I₀ =>
      30*((a i.val).spread t₀ (fun _ => 1)+(a j.val).spread t₀ (fun _ => 1)) <
        ρ ((a i.val).pivot id (fun _ => 1) - (a j.val).pivot id (fun _ => 1)) := by
    intro i j hij
    exact (hs.apart p.wide.le i.property j.property (Subtype.val_injective.ne hij)).moves
      p.wide.le one_pos one_pos (by norm_num) (by norm_num) (by simp)
  have hh := p.source.separated p.product (he.collect hx z) hsep
  rw [hs.pay p.wide.le q₀ p.positive] at hh
  refine Eq.trans_le (integral_congr_ae ?_) hh
  exact .of_forall fun ω => by
    simpa only [product_value] using congrFun (hs.multiply p.wide.le X).symm ω

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
