module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! With the observation depth fixed, discard the near and far contributions in the norm of the whole ordinary measurement. All spatial sums retain their original signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset WordJet PowerSeries Reference Real
open Survey (Index)
open Fold.Density (sheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a n k M L : ℕ} {σ W R E E' α β : ℝ} {p : List Signal.Mark}
    (K : Channel a A) (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

local notation "T" => Survey.panel K Y m p
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "c₀" => C (1/2:ℝ) * Profile.Panel.series T G x
local notation "δ" => exp (-σ*W)
local notation "R₁" => R*exp ((σ-E')*W)
local notation "err" => exp (-((3*L+1:ℕ):ℝ)*j)

set_option maxHeartbeats 1500000 in
theorem estimate (h : Placed p δ R₁) (hn : ⌊R₁⌋₊ ≤ n) (hb : p.length ≤ j)
    (hu : (n:ℝ) ≤ exp (L*(j:ℝ))) (hj : ((M:ℝ)+3)*W ≤ j)
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hs : 1 ≤ R₁)
    (ha : 0 < α) (ha' : 0 < β) (hσ : E+((M:ℝ)+3) ≤ σ*α)
    (hσ' : E'+((M:ℝ)+3) ≤ (σ-E')*β)
    (hd : ∀ i : Index p, 1 ≤ (p.get i).2.1*δ)
    (hi : ∀ i : Index p, ∀ v : Site, ‖v‖ ≤ exp (L*(j:ℝ)) → ‖v‖ ≤ (p.get i).2.1*δ →
      let d := (p.get i).2.1
      let r := max ‖v‖ 1
      testNorm k 1 (near T U s j V x y (p.get i).1 d i v) ≤
        exp (E*W)*(r^3)⁻¹*(r/d)^α + err)
    (ho : ∀ c : Site, R₁ ≤ ‖c‖ → ‖c‖ ≤ exp (L*(j:ℝ)) →
      let Z := exp (E'*W)*(‖c‖^3)⁻¹*(R/‖c‖)^β + err
      testNorm k 1 (magnetic T U s j V x y c) ≤ Z ∧
      ∀ i : Index p, testNorm k 1 (c₀ * reference T U s j V x y c i) ≤ Z) :
    testNorm k 1 ((∑ c ∈ box n, sheet T U s j V x y c) -
      retained K Y m U s j V x y p δ R₁) ≤ (1+2*(j:ℝ))*cost M L W j := by
  refine charge K Y m U s j V x y h hn hb (cost_nonneg ..) ?_ ?_ ?_
  · exact fun i => close hu hj ha hW hσ (hd i) (h.offset_subset hn i) _ (hi i)
  · exact remote hu hj ha' hW hσ' hR hs _ fun c hc hv => (ho c hc hv).1
  exact fun i => remote hu hj ha' hW hσ' hR hs _ fun c hc hv => (ho c hc hv).2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
