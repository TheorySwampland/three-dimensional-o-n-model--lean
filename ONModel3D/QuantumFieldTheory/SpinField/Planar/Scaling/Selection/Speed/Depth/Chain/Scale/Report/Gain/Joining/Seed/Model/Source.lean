module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Uniform
import Mathlib.Tactic.Positivity

/-! Choose the clipping speed and all initial controls before the
family, private trial and track. The true energy is common to the
moment and full-trial estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory

open Real (exp)
namespace Model

def Uniform (ν : ProbabilityMeasure Ω) (m : ℕ) (κ : ℝ) (B : ℕ → ℝ) (C : ℝ)
    (start j : ℕ) (H d : ℝ) (c : Controls) :=
  ∀ {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {l : Filter ι} {f : Family ι A ν m}
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G),
      y.Covers l → y.Screen t l start j H d → y.Density t l C → y.Smooth l B →
        Source l (y.trial t) c

theorem uniform {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m : ℕ) {κ H d : ℝ} (hκ : 0 < κ) (hu : κ ≤ 1) (B : ℕ → ℝ) (C : ℝ)
    {start : ℕ} (hs : 8 ≤ start) (j : ℕ) (hH : 0 ≤ H) (hd : 0 < d)
    {k : ℕ} (hk : 256 ≤ k) :
    ∃ c : Controls, c.k = k ∧ c.κ = κ ∧ Uniform ν m κ B C start j H d c := by
  have hk₁ : 1 ≤ k+1 := by omega
  obtain ⟨M,hM,hm⟩ := Energy.opening hν hk₁ hκ hu B C
  obtain ⟨D,hD,hp⟩ := Energy.prices hν hk₁ hκ hu C hH hd
  let a := d/4/((k+1:ℕ):ℝ)
  let r := min (d/15) (min (d/(k+1:ℕ)) (a/3/k))
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ d/15 := min_le_left _ _
  have hr₂ : r*(k+1:ℕ) ≤ d :=
    (le_div_iff₀ (by positivity : (0:ℝ) < (k+1:ℕ))).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hr₃ : r*k ≤ a/3 :=
    (le_div_iff₀ (by positivity : (0:ℝ) < k)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let K := (1+(box m).card*M)*exp (a/3*8)+(box m).card*D
  let Y := Energy.ceiling (k+1) (a/3) K H
  have hY : 1 ≤ Y := le_max_left _ _
  refine ⟨⟨start,j,k,r,κ,Y,max Y H,hs,hk,hr,hκ,hY,le_max_left _ _⟩,rfl,rfl,?_⟩
  intro ι A U _ _ _ _ _ _ _ _ l f ρ J b G y t hc h hw hb
  have hx := (y.radii t hc hw hb h hH hk₁ hm hp).steps ha (by positivity) (by positivity)
  exact ⟨y.base t hc,(y.windows t hc hs h).weaken hH (le_max_right _ _) hr₁,
    hx.estimates (by positivity) (by positivity) hH hr₃ hr₂ h.local_view⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
