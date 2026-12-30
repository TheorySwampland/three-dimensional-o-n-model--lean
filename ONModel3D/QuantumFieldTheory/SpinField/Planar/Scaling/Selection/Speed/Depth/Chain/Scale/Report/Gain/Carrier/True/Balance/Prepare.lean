module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Block
import Mathlib.Tactic.Positivity

/-! Choose the common history and its probability floor before the
moment order or the two input widths are specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (drop rule)
open Real (exp)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Tier (Route coarse duo)
open Feedback (summed)
open UniqueCFT.Report (Law)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] {m L : ℕ} {P : Sensor A 0 L} {O : Sensor A 0 (combine m L)}
    {K : Channel (width m) A} {p p' : Letters A} {κ δ : ℝ}

/-- A physical update with common moment bounds at both sizes. -/
structure Update (ν : ProbabilityMeasure Ω) (hc : Meet.Mixing.Interior K)
    (κ δ : ℝ) (B : ℕ → ℝ) where
  L : ℕ
  P : Sensor A 0 L
  O : Sensor A 0 (combine m L)
  p : Letters A
  p' : Letters A
  base : Reported ν p P κ δ
  top : Reported ν p' O κ δ
  hh : Homogeneous p
  hh' : Homogeneous p'
  push : K.push p = p'
  coarsen : O = coarse (grouped P m) (Meet.Terminal.rule hc 0)
  positive : 1 ≤ L
  tame : Tamed ν B L
  next : Tamed ν B (combine m L)

variable {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ}

abbrev Update.Linked (s : Update ν hc κ δ B) (J : Word A m → Law U) (b : U → A)
    (k : ℕ) (d M : ℝ) (f : Payment (Word A m × U)) :=
  Side s.base s.top s.hh s.hh' s.push J b k d M f

theorem prepare (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ),
    ∀ {A Z : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      {m : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (w : Tier.Trail Z)
      (H : Word A m → Law Z) {κ δ : ℝ}, 0 < δ → δ ≤ δ₀ → 0 < κ → κ ≤ 1 →
      ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (_ : MeasurableSpace U)
        (_ : MeasurableSingletonClass U) (J : Word A m → Law U) (b : U → A),
      (∀ u (g : A → ℝ), (J u).mean (g ∘ b) = (Meet.Terminal.rule hc 0 u).mean g) ∧
      ∃ n : ℕ, ∃ κ₀ > (0:ℝ), κ₀ ≤ 1 ∧
      ∀ k : ℕ, 0 < k → ∀ B : ℕ → ℝ, (∀ j, 0 ≤ B j) →
      ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ s t : Update ν hc κ δ B,
      w.Start (grouped s.P m) (Meet.Terminal.rule hc 0) H (δ/2) →
      w.Start (grouped t.P m) (Meet.Terminal.rule hc 0) H (δ/2) →
      ∃ f g : Payment (Word A m × U),
        Total ν (Hidden s.P m J) (Hidden t.P m J) (b ∘ Prod.snd) κ₀ δ n f g ∧
        s.Linked J b (2*k) d M f ∧ t.Linked J b (2*k) d M g := by
  obtain ⟨δ₀,hδ₀,hpair⟩ := paired hν
  refine ⟨δ₀,hδ₀,?_⟩
  intro A Z _ _ _ _ _ _ _ _ m K hc w H κ δ hδ hsmall hκ hκ'
  obtain ⟨r,he,hr⟩ := w.route (Meet.Terminal.rule hc 0) H hδ
  obtain ⟨U,_,_,_,_,J,b,hb,hstep⟩ := hpair hc r he
  obtain ⟨u,hu,hvalid⟩ := suitable r
  let ε := min κ (min u (κ^(box m).card))
  have hε : 0 < ε := lt_min hκ (lt_min hu (by positivity))
  have ha : ε ≤ κ := min_le_left _ _
  have hε' : ε ≤ 1 := ha.trans hκ'
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,J,b,hb,
    r.length,ε,hε,hε',?_⟩
  intro k hk B hB
  obtain ⟨d,hd,M,hM,hstep⟩ := hstep ε hε hε' k hk B hB
  have hs (s : Update ν hc κ δ B)
      (hx : w.Start (grouped s.P m) (Meet.Terminal.rule hc 0) H (δ/2)) :
      Suitable r (grouped s.P m) ε δ := by
    refine hvalid ((min_le_right _ _).trans (min_le_left _ _))
      (Tier.grouped_repeated s.base.repeated m) ?_ (hr _ hx)
    intro σ i y
    have ht : ε ≤ κ^(box m).card := (min_le_right _ _).trans (min_le_right _ _)
    exact ht.trans (Tier.grouped_floor hκ s.base.floor m σ i y)
  refine ⟨d,hd,M,hM,fun s t h₁ h₂ => ?_⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := hstep (Tier.reported_mono s.base hε ha le_rfl)
    (Tier.reported_mono s.top hε ha le_rfl) (Tier.reported_mono t.base hε ha le_rfl)
    (Tier.reported_mono t.top hε ha le_rfl) s.hh s.hh' t.hh t.hh' s.push t.push
    hsmall s.positive t.positive s.tame s.next t.tame t.next s.coarsen t.coarsen (hs s h₁) (hs t h₂)
  exact ⟨f,g,hfg,⟨hf.output,hf.paid,hf.price⟩,⟨hg.output,hg.paid,hg.price⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
