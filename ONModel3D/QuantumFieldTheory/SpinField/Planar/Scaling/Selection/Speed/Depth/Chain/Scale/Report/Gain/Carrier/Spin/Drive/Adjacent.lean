module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Balance
import Mathlib.Tactic.Positivity

/-! Charge each adjacent pair on a fixed schedule. A positive
trial needs only its own stationary charge. The other member of
the comparison supplies an actual physical update. -/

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

structure Adjacent (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (hκ : 0 < κ)
    (μ : Schedule) (r : Route A (Word A m)) (I : ℕ) (d D : ℝ)
    (p p' : Letters A) (f f' : ∀ n, Word A n → ℝ) : Prop where
  base : Calibrated β κ I d D p f
  top : Calibrated β κ I d D p' f'
  averaged : Relative.Calibrated p I d D (average β f)
  push : K.push p = p'
  screen : Screened μ r p (positive base.lower hκ) d D
  charged : Charged μ r base.homogeneous top.homogeneous (positive base.lower hκ)
    (positive top.lower hκ) push (2*I) d D f f'

def Coarsened (ν : ProbabilityMeasure Ω) (hc : Meet.Mixing.Interior K) (κ δ : ℝ)
    (p p' : Letters A) : Prop :=
  ∃ (L : ℕ) (P : Recovery.Letter.Sensor A 0 L) (O : Recovery.Letter.Sensor A 0 (combine m L)),
    Reported ν p P κ δ ∧ Reported ν p' O κ δ ∧ O = Tier.coarse (grouped P m) (Meet.Terminal.rule hc 0)

variable {p₀ p₁ : Letters A} {f₀ f₁ : ∀ n, Word A n → ℝ}

theorem Calibrated.mono (h : Calibrated β κ I d D p₀ f₀) (hd : d' ≤ d) (hD : D ≤ D') :
    Calibrated β κ I d' D' p₀ f₀ :=
  ⟨h.homogeneous,h.lower,h.symmetric,h.calibrated.mono hd hD⟩

theorem Adjacent.mono (h : Adjacent β K hκ μ r I d D p₀ p₁ f₀ f₁)
    (hd : d' ≤ d) (hD : D ≤ D') : Adjacent β K hκ μ r I d' D' p₀ p₁ f₀ f₁ :=
  ⟨h.base.mono hd hD,h.top.mono hd hD,h.averaged.mono hd hD,h.push,
    h.screen.mono h.averaged.decays.nonneg hd hD,h.charged.mono hd hD⟩

structure Prepared (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (hκ : 0 < κ) (μ : Schedule) (r : Route A (Word A m)) (l : Filter ℕ) (w : ℕ → ℝ)
    (p : ℕ → ℤ → Letters A) (f : ℕ → ℤ → ∀ n, Word A n → ℝ) : Prop where
  homogeneous : ∀ᶠ n in l, ∀ j, Homogeneous (p n j)
  stage : ∀ I : ℕ, 1 ≤ I → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    Along l w (fun n j => Adjacent β K hκ μ r I d D (p n j) (p n (j+1)) (f n j) (f n (j+1)))

variable {l : Filter ℕ} {w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A}
    {f g : ℕ → ℤ → ∀ n, Word A n → ℝ}

theorem Prepared.side (h : Prepared β K hκ μ r l w p f) : Side β l w p f := by
  refine ⟨h.homogeneous,?_,?_⟩
  · intro I hI
    obtain ⟨d,hd,D,hD,hh⟩ := h.stage I hI
    refine ⟨d,hd,D,hD,fun B => ?_⟩
    filter_upwards [hh B] with n hn j hj
    exact ⟨(hn j hj).base.symmetric,(hn j hj).base.calibrated.decays⟩
  intro I hI
  obtain ⟨d,hd,D,hD,hh⟩ := h.stage I hI
  refine ⟨d,hd,D,hD,fun B => ?_⟩
  filter_upwards [hh B] with n hn j hj
  exact (hn j hj).averaged

theorem Exchange.source (h : Exchange ν η) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hk : Respects β K) (hκ' : κ ≤ 1) (hδ : δ ≤ η)
    (hp : Prepared β K hκ μ r l w p f) (hq : Prepared β K hκ μ r l w q g)
    (hu : Along l w (fun n j => Coarsened ν hc κ δ (q n j) (q n (j+1)))) :
    Source β K l w p q f g := by
  refine ⟨hp.side,hq.side,?_⟩
  intro k hk' n hn
  obtain ⟨I,hI,hx⟩ := h hc r hr β hk κ hκ hκ' k n hk' hn
  obtain ⟨d₀,hd₀,D₀,hD₀,hf⟩ := hp.stage I hI
  obtain ⟨d₁,hd₁,D₁,hD₁,hg⟩ := hq.stage I hI
  obtain ⟨J,hJ,e,he,b,hb,u,hx⟩ := hx (min d₀ d₁) (lt_min hd₀ hd₁)
    (max D₀ D₁) (hD₀.trans_le (le_max_left _ _))
  refine ⟨J,hJ,e,he,b,hb,u,?_⟩
  intro a
  obtain ⟨C,hC,ε,hε,hx⟩ := hx a
  refine ⟨C,hC,ε,hε,fun B => ?_⟩
  filter_upwards [hf B,hg B,hu B] with i hf hg hu j hj
  have h₁ := (hf j hj).mono (min_le_left d₀ d₁) (le_max_left D₀ D₁)
  have h₂ := (hg j hj).mono (min_le_right d₀ d₁) (le_max_right D₀ D₁)
  obtain ⟨L,P,O,hP,hO,heq⟩ := hu j hj
  exact hx μ _ _ _ _ _ _ _ _ h₁.base h₁.top h₂.base h₂.top h₁.push h₂.push
    h₁.screen h₁.charged h₂.charged P O hδ hP hO heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
