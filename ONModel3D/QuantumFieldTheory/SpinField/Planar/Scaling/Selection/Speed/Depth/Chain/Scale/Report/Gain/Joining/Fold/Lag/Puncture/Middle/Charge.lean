module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Forecast
import Mathlib.Tactic.Ring

/-! Transfer the reduced conditional numerator and its marginal price to the actual larger table while preserving the old magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16

open WordJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s k B : ℕ} {S : Finset Site} {R : ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (mark : Fin 2 → A → ℝ) (x : X)
    (hσ : 0 < σ) (hw : 0 ≤ W)
    (ht : Expense.Record K (max g 16) j [reduced σ W (p.get i)])
    (hs : Survey.sites K (shell m (max g 16) (thickness 4 j)) [reduced σ W (p.get i)] ⊆ S)
    (hd : (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖)
    (hi : ¬ distant g c (p.get i))
    (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
local notation "v₀" => reduced σ W (p.get i)
local notation "z₀" => (StatisticalMechanics.move c (box r) : Set Site)
local notation "Y₁" => ring m g j σ W (p.get i)
local notation "E₀" => (univ.erase i)
local notation "U₀" => Finset.Subset.trans (Entry.Single.within (Expense.Record.single ht (only v₀))) hs
local notation "R₀" => Entry.sample K Y₁ U₀
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "L₀" => Profile.test U s (-(j:ℤ))
local notation "M₀" => signal h mark U s j x i

open PowerSeries
variable (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    {n : ℕ} {H ε γ : ℝ}
local notation "Q₀" => TreeJet.table hb S x
local notation "mass₀" => Inner.mass K g₁ j U s v₀
local notation "tilt₀" => Inner.tilt K g₁ j U s v₀ x
local notation "num₀" => Inner.numerator K g₁ j U s mark v₀ x H
local notation "d₀" => Relay.Positive.divisor mark U s (-(j:ℤ)) x (Prod.fst (Prod.snd (p.get i)))

open Condition (atom inverse forecast)
open Meet.Reading (project)
local notation "Y₂" => shell m g₁ H₀
local notation "o₀" => Survey.Output Y₂ [v₀] A (only v₀)
local notation "P₀" => Survey.singleDraw K Y₂ [v₀] (only v₀)
local notation "A₀" => Survey.marker K Y₂ mark [v₀] (only v₀)

include hc

theorem charged (o : o₀) : (Q₀).charge R₀ o = mass₀ o := by
  erw [Model.charge,table_mass,Inner.mass,hc hs (P₀ o)]
  rfl

theorem density (o : o₀) : (Q₀).tilt R₀ o = tilt₀ o := by
  erw [Model.tilt,table_density,Inner.tilt,hc hs (P₀ o)]
  rfl

set_option maxHeartbeats 1700000 in
theorem measured (o : o₀) :
    (Q₀).law (atom R₀ o * M₀) = L₀ (fun y => P₀ o y * A₀ y) x * d₀ := by
  erw [ambient_read hb hc x hs (fun y => P₀ o y * A₀ y),Model.raw,← Model.law_mul]
  refine congrArg (Q₀).law (funext fun y => ?_)
  change C (P₀ o (project hs y)) * (C (A₀ (project hs y)) * d₀) =
    C (P₀ o (project hs y) * A₀ (project hs y)) * d₀
  erw [map_mul,mul_assoc]

set_option maxHeartbeats 1600000 in
theorem factor (hp : 0 < H) (o : o₀) :
    forecast Q₀ R₀ M₀ o = (tilt₀ o)⁻¹ * num₀ o * (C H * d₀) := by
  erw [forecast,inverse,charged x ht hs hb hc o,density x ht hs hb hc o,
    measured h mark x ht hs hb hc o,Inner.numerator,mul_inv,map_mul]
  have h₁ : C H⁻¹ * C H = (1 : Direction) := by
    rw [← map_mul,inv_mul_cancel₀ hp.ne',map_one]
  erw [← mul_one (C _ * _ * _ : Direction),← h₁]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
