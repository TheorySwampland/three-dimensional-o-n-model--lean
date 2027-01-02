module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Match
import Mathlib.Tactic.Positivity

/-! Join the exterior determinant, the two actual translations, and the original conditional readings. Both determinants share exactly one clipped and centered charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference PowerSeries WordJet TreeJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j m k P M : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {x y : X} {mark : Fin 2 → A → ℝ}
    {τ ε B H E L ρ a : ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {hb : Baseline U s (-(j:ℤ))}
    {V : X → X → (↥(box (j^2)) → A) → Direction} {i : Survey.Index p} {v : Site}
    {h : Survey.sites K Y p ⊆ S}
    {hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S}
    {hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S}
    {hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S}

theorem paired (hj : 6 ≤ j) (ha : 0 ≤ a) (haj : a ≤ j)
    (hH : 0 ≤ H) (hE : 0 ≤ E) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hP : H+E+M+1 ≤ P) (hρ : 0 ≤ ρ)
    (hpay : ∀ n ≤ p.length, exp (8*ε*j)*B^n*exp (ε*j) ≤ exp (E*a))
    (hmat : Matched hb K Y mark p h hc V x y i k τ P)
    (hclip : Axial.Clipped hb mark V x y i v k τ (exp (-(P:ℝ)*j)) h hc hplus hminus)
    (hdual : Dual hb mark V x y i v k τ ε B H P L h hc hplus hminus)
    (harea : L ≤ exp (ε*j)*ρ + exp (-(P:ℝ)*j)) :
    testNorm k 1 (near (Survey.panel K Y mark p) U s j V x y (p.get i).1 (p.get i).2.1 i v)
      ≤ exp (E*a)*ρ + exp (-(M:ℝ)*j) := by
  have h₀ := zero_le_one.trans hB
  have h₁ : 1 ≤ exp (ε*j) := Real.one_le_exp_iff.mpr (by positivity)
  have hp := hpay _ (count K Y mark p i)
  have hl : 0 ≤ exp (8*ε*j)*B^((Survey.panel K Y mark p).legs.erase i).card :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg h₀ _)
  obtain ⟨hplain,hins⟩ := hmat
  obtain ⟨⟨ht,hr⟩,⟨ht',hr'⟩⟩ := hclip
  obtain ⟨hf,hg⟩ := hdual
  exact average
    (cancel hj ha haj hH hE hl h₁ hp hρ hP hins hplain ht hr
      hf.first hf.second hf.inserted hf.difference harea)
    (cancel hj ha haj hH hE hl h₁ hp hρ hP hins hplain ht' hr'
      hg.first hg.second hg.inserted hg.difference harea)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
