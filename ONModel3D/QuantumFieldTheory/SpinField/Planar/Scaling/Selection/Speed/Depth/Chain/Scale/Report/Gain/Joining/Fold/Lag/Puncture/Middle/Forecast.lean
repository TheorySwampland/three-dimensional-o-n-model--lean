module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Normalize
import Mathlib.Tactic.Positivity

/-! At every fixed moment order the new forecast costs at most one factor for the change of radius and a freely chosen small exponential loss. -/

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

variable [MeasurableSpace A] {v : Letters A}
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = Meet.Mixing.mean v T)
local notation "H₁" => Inner.height K g j mark p v i σ W

include hc he in
set_option maxHeartbeats 1800000 in
theorem shifted_cost (hε : 0 < ε) (hX : 2*(k+1:ℝ) ≤ exp (ε*j)) (hn : 1 ≤ n)
    (hu : Whitney.Mark.Normal K g j mark p U s x k (Arm.test ε k j) γ)
    (hv : Inner.Cost K g₁ j k n U s mark v₀ x H₁ (exp (ε*j))) :
    ∑ o, (Q₀).charge R₀ o * testNorm k 1 (Condition.forecast Q₀ R₀ M₀ o)^n ≤
      (exp (σ*W)*exp (ε*j)^9)^n := by
  have hh := charged x ht hs hb hc
  refine le_trans (le_of_eq (sum_congr rfl fun o _ =>
    congrArg (· * testNorm k 1 (Condition.forecast Q₀ R₀ M₀ o)^n) (hh o))) ?_
  have h₁ := old_unit mark x hc he hε hu hv.positive
  refine normalized (d := tilt₀) (u := Inner.numerator K g₁ j U s mark v₀ x H₁)
    (Real.exp_pos _).le hX hn ?_ ?_ hv.tilt hv.numerator h₁
    (factor h mark x ht hs hb hc hv.positive)
  · intro o
    erw [← hh]
    exact Model.charge_nonneg ..
  intro o
  exact Profile.unit_zero (Profile.test_graded U s (-(j:ℤ)) _) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
