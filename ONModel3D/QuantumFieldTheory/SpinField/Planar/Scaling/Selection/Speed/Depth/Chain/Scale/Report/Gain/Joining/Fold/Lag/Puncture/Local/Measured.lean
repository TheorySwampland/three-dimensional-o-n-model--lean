module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same true word gives a high moment of every projected subproduct. A strong bound is used only for a bounded set of original letters. -/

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

open Condition (Strong strong_uniform predicted)
open Real (exp exp_pos)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {v : Letters A} {g k n : ℕ} {H R : ℝ}

local notation "Y₁" => Survey.shell m g (Survey.thickness 4 j)
variable (hi : Survey.sites K (Survey.shell m g (Survey.thickness 4 j)) p ⊆ S)
    (he : ∀ E, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := E) = Meet.Mixing.mean v E)
    (hp : Measured K g mark v U s j k x p H)
local notation "M₁" => signal hi mark U s j x
local notation "R₁" => Density.Still.gate hi
include hp

omit [MeasurableSingletonClass A] in
theorem Measured.single (hR : exp (H*j) ≤ R) (i : Index p) :
    Strong Q₀ k R (M₁ i) :=
  strong_uniform ((exp_pos _).le.trans hR) fun _ => (hp.2.1 i _).trans hR

omit [MeasurableSingletonClass A] in
theorem Measured.originals (hH : 0 ≤ H) (hR : exp (H*j)^n ≤ R)
    (hl : p.length ≤ n) (E : Finset (Index p)) :
    Strong Q₀ k R (∏ i ∈ E, M₁ i) := by
  refine strong_uniform ((pow_nonneg (exp_pos _).le _).trans hR) fun a => ?_
  have hc : E.card ≤ n := (card_le_univ E).trans (by simpa [Index] using hl)
  rw [Finset.prod_apply]
  refine le_trans ?_ ((pow_le_pow_right₀
    (Real.one_le_exp_iff.mpr (mul_nonneg hH (Nat.cast_nonneg _))) hc).trans hR)
  simpa only [prod_const] using WordJet.prod_le (test_one k 1).le E
    (fun i => M₁ i a) (B := fun _ => exp (H*j)) fun i _ => hp.2.1 i _

include he hc in
theorem Measured.projected (hR : exp (H*j) ≤ R) (E : Finset (Index p)) :
    Strong Q₀ k R (∏ i ∈ E, predicted Q₀ R₁ M₁ i) := by
  rw [← projected_product hb hc hi mark x E]
  refine Condition.reported _ _ ((exp_pos _).le.trans hR) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hR 72)
  let T := Survey.panel K Y₁ mark p
  let f := fun o : Survey.Record Y₁ p A => ∏ i ∈ E, T.leg G₀ o i x
  exact (Density.Still.measured hi hb he x mark (fun o => testNorm k 1 (f o)^72)).trans_le
    (hp.2.2 E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
