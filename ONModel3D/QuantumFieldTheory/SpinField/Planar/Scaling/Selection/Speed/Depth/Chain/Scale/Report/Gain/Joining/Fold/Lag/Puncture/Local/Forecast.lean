module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Select
import Mathlib.Tactic.Ring

/-! Cancel the original panel factors on a single terminal gate. Both the ordinary leg and its variation use the measured two-point divisor without differentiating that divisor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Fold.Density (hole)
open Fold.Density.Still (gate)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {p : List Signal.Mark} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (h : Survey.sites K Y p ⊆ S) (mark : Fin 2 → A → ℝ) (x : X)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X)

local notation "Q₀" => TreeJet.table hb S x
local notation "G₀" => Profile.test U s (-(j:ℤ))
local notation "T₀" => Survey.panel K Y mark p
local notation "Z₀" => Relay.center Q₀ (V x y ∘ crop hv)

open Condition (atom forecast inverse)
open Profile (base unitSeries)

def signal (h : Survey.sites K Y p ⊆ S) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s j : ℕ) (x : X) (i : Index p) (a : ↥S → A) :=
  original mark U s j x (p.get i)
    (a ⟨(p.get i).1,h (Survey.included K Y p i (by simp [Survey.support]))⟩)

local notation "M₀" => signal h mark U s j x
local notation "unitAt" => Relay.Positive.divisor mark U s (-(j:ℤ)) x

variable (o : Survey.Record Y p A) (i : Index p)

include hc in
theorem gate_inverse :
    inverse Q₀ (gate h i) (o i) =
      C (base (G₀ ((T₀).marginal o i)))⁻¹ * (unitSeries (G₀ ((T₀).marginal o i)) x)⁻¹ := by
  erw [inverse,Model.charge,Model.tilt,table_mass,table_density,hc h ((T₀).marginal o i)]
  rfl

theorem marked_atom :
    atom (gate h i) (o i) * M₀ i =
      fun a => C ((T₀).marked o i (project h a)) * unitAt (p.get i).2.1 := by
  funext a
  change C ((T₀).marginal o i (project h a)) *
    (C (Survey.marker K Y mark p i (project h a)) * unitAt (p.get i).2.1) = _
  erw [← mul_assoc,← map_mul]
  rfl

include hc in
theorem marked_read :
    (Q₀).law (atom (gate h i) (o i) * M₀ i) =
      G₀ ((T₀).marked o i) x * unitAt (p.get i).2.1 := by
  erw [marked_atom,ambient_read hb hc x h ((T₀).marked o i)]
  exact Model.law_mul _ _ _

include hc in
theorem marked_hole :
    (Q₀).law (atom (gate h i) (o i) * (M₀ i * Z₀)) =
      hole U s j V x y c ((T₀).marked o i) * unitAt (p.get i).2.1 := by
  erw [← mul_assoc,marked_atom,ambient_hole hb hc x h hv V y ((T₀).marked o i),
    ← Model.law_mul]
  refine congrArg (Q₀).law (funext fun a => ?_)
  exact mul_right_comm _ _ _

include hc in
theorem leg_prediction :
    (T₀).leg G₀ o i x = forecast Q₀ (gate h i) (M₀ i) (o i) := by
  have he : G₀ (pairTest mark (p.get i).2.1) = G₀ ((T₀).pair i) :=
    reference_read p mark K Y hc i
  erw [forecast,gate_inverse hb hc h mark x o i,marked_read hb hc h mark x o i,
    Profile.Panel.leg,Profile.Panel.scale,PowerSeries.mul_inv_rev,mul_inv,map_mul,
    Relay.Positive.divisor,reciprocal,he]
  ring

include hc in
theorem charge_prediction :
    Density.logChange (G₀ ((T₀).marginal o i)) x (hole U s j V x y c ((T₀).marginal o i)) =
      forecast Q₀ (gate h i) Z₀ (o i) := by
  erw [forecast,gate_inverse hb hc h mark x o i,Density.logChange,
    ambient_hole hb hc x h hv V y ((T₀).marginal o i),mul_left_comm,← mul_assoc]
  rfl

include hc in
theorem vary_prediction :
    vary T₀ G₀ x (hole U s j V x y c) o i =
      Condition.variation Q₀ (gate h i) (M₀ i) Z₀ (o i) := by
  have he : G₀ (pairTest mark (p.get i).2.1) = G₀ ((T₀).pair i) :=
    reference_read p mark K Y hc i
  erw [vary,Condition.variation,Pi.sub_apply,Pi.mul_apply,
    leg_prediction hb hc h mark x o i,charge_prediction hb hc h mark x hv V y o i]
  refine congrArg (· - _) ?_
  erw [forecast,gate_inverse hb hc h mark x o i,marked_hole hb hc h mark x hv V y o i,
    Profile.Panel.scale,PowerSeries.mul_inv_rev,mul_inv,map_mul,Relay.Positive.divisor,
    reciprocal,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
