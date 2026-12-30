module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Expand one active segment from its actual inputs.
Accumulating the translation corrections preserves the same
recorded kernels and costs a fixed exponential in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Recovery.Layer.Band (Tree.Visits)
open Recovery.Layer.Band.Tree (power)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Sweep (History)
open Feedback (summed)
open Recovery.Letter (Word)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A}

def Generates (Y : Measurement I ν U β q) (k N : ℕ) (ρ ρ₀ d D d' b S C : ℝ) : Prop :=
  ∀ {a n : ℕ} (h : ∀ i V x, 0 < entries (chain q a i) V x)
    (hh : ∀ i, Homogeneous (chain q a i)) {V : ℕ → ∀ r, Word A r → ℝ} {D₀ y B T P : ℝ},
    Active Y a n → Drive.Inputs β U (chain q a) V k N n d' b D₀ B y →
    (∀ j ≤ n, Decays (chain q a j) (2*k) d T (V j)) →
    0 < y → 0 ≤ B → Drive.Clips m N n S D₀ ρ₀ y → Drive.Pays m n C B P →
    ∃ E : Entry I q a, Recorded Y n E ∧
      E.history.Estimates h k n d D ρ y ∧ E.history.Related hh V k n d T P

theorem generate (I : Type) [Fintype I] (hν : IsFreeBoundaryState betaChi ν)
    {H : ℝ} (hH : 0 < H) (hp : Pin H) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] {m : ℕ} {U : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
      {q : ℕ → Letters A} (Y : Measurement I ν U β q),
      1 ≤ m → Y.δ ≤ δ₀ → 2*((width m:ℝ)^3*H*Y.η) ≤ 1 →
    ∀ k : ℕ, 2 ≤ k → ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∃ ρ₀ ∈ Set.Ioo (0:ℝ) 1,
      ∀ N : ℕ, ∀ d' > (0:ℝ), ∀ b > (0:ℝ), ∀ d₀ > (0:ℝ),
      ∃ d > (0:ℝ), d ≤ d₀ ∧ ∃ D > (0:ℝ), ∃ S > (0:ℝ), ∃ C > (0:ℝ),
        Generates Y k N ρ ρ₀ d D d' b S C := by
  obtain ⟨δ₁,hδ₁,hst⟩ := Stage.expansion_after (I := I) hν hH hp
  obtain ⟨δ₂,hδ₂,hcp⟩ := Couple.Expansion.coupled (E := I → ℝ) hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ m U β q Y hm hδ hη k hk
  obtain ⟨d₁,hd₁,ρ,hρ,ρ₀,hρ₀,hs⟩ := hst hm Y.amplitude k (by omega) Y.κ Y.positive
  obtain ⟨c,hc,C,hC,hcp⟩ := hcp k (by omega)
  refine ⟨ρ,hρ,ρ₀,hρ₀,?_⟩
  intro N d' hd' b hb d₀ hd₀
  let d := min d₀ (min d₁ (min (d'/2) (min c (b/2))))
  have hd : 0 < d := lt_min hd₀ (lt_min hd₁ (lt_min (half_pos hd') (lt_min hc (half_pos hb))))
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ min (d'/2) (min c (b/2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hdd : 2*d ≤ d' := by linarith only [hd₂.trans (min_le_left _ _)]
  obtain ⟨D,hD,hS⟩ := hs d hd hd₁'
  obtain ⟨S,hS,h⟩ := hS N
  refine ⟨d,hd,min_le_left _ _,D,hD,S,hS,C,hC,?_⟩
  intro a n hq hh V D₀ y B T P ha hz hV hy hB hclip hpay
  obtain ⟨t,𝒱,g,hg⟩ := ha
  have hs : ∀ i < n, U.push (chain q a i) = chain q a (i+1) :=
    fun i hi => g.push (i+1) (by omega)
  obtain ⟨z,hz,hz₀,hz₁⟩ := hz hh hq hs
  obtain ⟨Λ,hΛ₀,hΛ⟩ := g.exists_low (fun i => Y.add (a+i)) (fun i => Y.smul (a+i))
  obtain ⟨M,L,A₀,W,w,hM,hx,hL,hw,hm',ha'⟩ :=
    h g (hδ.trans (min_le_left _ _)) hη hg (Λ := Λ) hΛ₀ hΛ (fun i _ => Y.even (a+i))
      Y.flat (z := z) (τ := Sweep.size D₀ y) (e := Sweep.entry y) hdd
      (fun i _ => Sweep.entry_pos hy i) hz hclip
  let E : Entry I q a := ⟨Λ,⟨M,L,A₀,W,w⟩⟩
  have hentry : Recorded Y n E := ⟨hΛ,hM,hh,hq,hs,fun i => summed (chain q a i) (z i),hx⟩
  refine ⟨E,hentry,⟨hL,hw,hm',ha'⟩,hV,?_⟩
  have hnew := hcp (q := chain q a) (hh := hh) (hq := hq) (hs := hs) g.interior
    (hδ.trans (min_le_right _ _)) hb hB
    (fun i t hi => hg (i+1) t (by omega)) hx (fun i => summed (chain q a i) (V i)) hz₀ hz₁
  intro j hj
  exact (hnew j hj).mono le_rfl (hd₂.trans (min_le_right _ _)) (hpay j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
