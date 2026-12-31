module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true reverse update through a fixed order at every radius of
a common outer panel. The spin threshold is fixed before the order,
and the input moment requirements precede the choice of decay rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference NonGaussian MeasureTheory
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (distance)
open Chain.Scale.Report.Gain.Carrier.Balance (PosteriorExpansion)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Route coarse)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update.Ring (Step Physical)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def length (j : ℕ) := 2*(2*j+1)

variable {ν : ProbabilityMeasure Ω} {η ε κ : ℝ} {A : Type}
    [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {m : ℕ} {K : Channel (width m) A}

theorem physical (h₀ : Physical ν η) (h₁ : PosteriorExpansion ν ε)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (j : ℕ) :
    ∃ I J : ℕ, 1 ≤ I ∧ 1 ≤ J ∧
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∀ e > (0:ℝ), ∀ b > (0:ℝ), ∀ u a w : ℕ,
    ∃ τ > (0:ℝ), ∃ ξ > (0:ℝ), ∃ l : ℕ, ∃ C > (0:ℝ),
    ∀ {s : ℕ} {p p' q z : Letters A} {f g H : Layers A} {y : ℝ}
      (hp : Lower p κ) (hp' : Lower p' κ) (hq : Lower q κ) (hz : Lower z κ),
      Homogeneous p → ∀ hh : Homogeneous q, K.push p = p' → K.push q = z →
      Relative.Calibrated p I d D f → Relative.Calibrated q I d D g →
      ∀ {r : ℕ} (P : Sensor A 0 r) (O : Sensor A 0 (combine m r)) {δ : ℝ}, δ ≤ min η ε →
      Reported ν q P κ δ → Reported ν z O κ δ →
      O = coarse (grouped P m) (Meet.Terminal.rule hc 0) →
      0 < y → y ≤ ξ → y^(-τ) ≤ (s:ℝ) → Chain.Scale.Report.distance (2*J) a p q ≤ y →
      Decays q (max (2*I) (order (length j) 2)) e y H →
      Couple.Shifts hh (2*I) b (y^(-(u:ℝ))) (summed q (Relative.variation p q f g)-summed q H) →
      Contrast (positive hp hκ) (positive hq hκ) w (y^(2*j+1)) →
      Contrast (positive hp' hκ) (positive hz hκ) w (y^(2*j+1)) →
      Reverse.Cost q (2*order (length j) 2) l (C*y^j)
        (gap hc (positive hq hκ) (length j) H
          (actual p (positive hq hκ) s) (actual p' (positive hz hκ) s)) := by
  let r := Route.last (Meet.Terminal.rule hc 0)
  obtain ⟨I,J,L,hI,hJ,_,ht⟩ := h₁ hc r rfl κ hκ (length j) 2 (by unfold length; omega) one_le_two
  refine ⟨I,J,hI,hJ,?_⟩
  intro d hd D hD e he b hb u a w
  obtain ⟨T,hT,τ,hτ,x,hx,hw⟩ := ht d hd D hD e he b hb u a
  obtain ⟨l,C,hC,ξ,hξ,hr⟩ := transfer h₀ m (length j) 2 w j L two_pos he
    (by norm_num : (0:ℝ) < 7) hT hτ
  refine ⟨τ,hτ,min ξ (min x 1),lt_min hξ (lt_min hx zero_lt_one),l,C,hC,?_⟩
  intro s p p' q z f g H y hp hp' hq hz hhp hh hpq hqz hf hg R P O δ hδ hP hO ho hy hy' hs hd' hH hZ ha ha'
  have h₁ := (le_min_iff.mp hy').1
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp (le_min_iff.mp hy').2
  have hstep : Step ν hc q z η :=
    ⟨hh,hqz,R,P,O,κ,δ,(le_min_iff.mp hδ).1,hP,hO,ho⟩
  refine hr hc (positive hp hκ) (positive hp' hκ) (positive hq hκ) (positive hz hκ)
    hy h₁ hs hstep hpq (hH.mono (le_max_right _ _) le_rfl h₃)
    (ha.priced s) (ha'.priced s) ((ha.one s).trans (ha'.one s).symm) (ha.near s) (ha'.near s) ?_
  intro N hN hN' n hn hn' X hX
  have hv := hw p q z f g H hp hq hhp hh hf hg P O (le_min_iff.mp hδ).2 hP hO ho
    y hy h₂ hd' (hH.mono (le_max_left _ _) le_rfl le_rfl) hZ N hN hN' n hn (Reverse.lift hn' X)
    (fun v => hX (Meet.Reading.project (Critical.Cut.box_subset hn') v))
    (fun v w hv => congrArg X (funext fun i => hv ⟨i.val,Critical.Cut.box_subset hn' i.property⟩ i.property))
  rw [show (length j:ℝ)/2 = ((2*j+1:ℕ):ℝ) by unfold length; push_cast; ring,
    Real.rpow_natCast] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
