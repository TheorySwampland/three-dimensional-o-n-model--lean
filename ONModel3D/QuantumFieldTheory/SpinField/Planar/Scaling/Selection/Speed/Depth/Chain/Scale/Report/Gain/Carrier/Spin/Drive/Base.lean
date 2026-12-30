module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One physical route and one common moment bound give all
adjacent charges with the prescribed reading order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route Symmetric Respects average)
open Balance (Schedule Screened Charged Update)

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m I : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {κ δ η d D d' D' : ℝ} {hκ : 0 < κ}
    {μ : Schedule} {r : Route A (Word A m)} {ν : ProbabilityMeasure Ω}

variable {l : Filter ℕ} {L : ℕ} {q : ℕ → Letters A}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

def atLevel (ν : ProbabilityMeasure Ω) (q : ℕ → Letters A)
    (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)) (i : ℕ) :=
  Tier.fixed ν (q i) (P i)

def Bounded (β : Group3 →* Equiv.Perm A) (κ : ℝ) (q : ℕ → Letters A)
    (g : ℕ → ∀ n, Word A n → ℝ) : Prop :=
  ∀ I : ℕ, 1 ≤ I → ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ i in atTop,
    Calibrated β κ I d D (q i) (g i) ∧ Relative.Calibrated (q i) I d D (average β (g i))

theorem Physical.backing (h : Physical ν η) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hδ : 0 < δ) (hδ' : δ ≤ η) (hκ' : κ ≤ 1) (hl : l ≤ atTop) (hm : 0 < m)
    (hh : ∀ i, Homogeneous (q i))
    {B : ℕ → ℝ} (hB : ∀ i, 0 ≤ B i)
    (ht : ∀ i, Balance.Tamed ν B (Chain.radius m L i))
    (hrep : ∀ᶠ i in atTop, Reported ν (q i) (P i) κ δ)
    (hcoarse : ∀ᶠ i in l, K.push (q i) = q (i+1) ∧
      P (i+1) = Tier.coarse (grouped (P i) m) (Meet.Terminal.rule hc 0) ∧
      r.Valid (grouped (P i) m) δ)
    (hb : Bounded β κ q (atLevel ν q P)) (μ : Schedule) :
    Backing β ν hc hκ δ μ r l q (atLevel ν q P) := by
  have hj := (tendsto_add_atTop_nat 1).eventually hrep
  refine ⟨hh,?_,?_⟩
  · filter_upwards [hrep.filter_mono hl,hj.filter_mono hl,hcoarse] with i hi hi' hu
    exact ⟨_,P i,P (i+1),hi,hi',hu.2.1⟩
  intro I hI
  obtain ⟨d₀,hd₀,D₀,hD₀,hb⟩ := hb I hI
  obtain ⟨d₁,hd₁,D₁,hD₁,hc'⟩ := h hc r hr κ hκ hκ' δ hδ hδ' B hB I hI
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,max D₀ D₁,hD₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hrep.filter_mono hl,hj.filter_mono hl,hcoarse,hb.filter_mono hl,
    ((tendsto_add_atTop_nat 1).eventually hb).filter_mono hl,
    ((Chain.radius_top hm L).eventually (eventually_ge_atTop 1)).filter_mono hl]
    with i hi hi' hu hb₀ hb₁ hL
  let s : Update ν hc κ δ B := ⟨_,P i,P (i+1),q i,q (i+1),hi,hi',hh i,hh (i+1),hu.1,
    hu.2.1,hL,ht i,ht (i+1)⟩
  obtain ⟨hs,ha⟩ := hc' μ s hu.2.2
  exact ⟨hb₀.1.mono (min_le_left _ _) (le_max_left _ _),
    hb₁.1.mono (min_le_left _ _) (le_max_left _ _),
    hb₀.2.mono (min_le_left _ _) (le_max_left _ _),hu.1,
    hs.mono hD₁.le (min_le_right _ _) (le_max_right _ _),
    ha.mono (min_le_right _ _) (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
