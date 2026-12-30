module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source
import Mathlib.Tactic.Positivity

/-! A common positive history for two physical updates. It carries both
exact likelihood decompositions and both limiting potential corrections. -/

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

def Tamed (ν : ProbabilityMeasure Ω) (B : ℕ → ℝ) (L : ℕ) :=
  Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure)

abbrev Hidden (P : Sensor A 0 L) (m : ℕ) (J : Word A m → Law U) :=
  duo (grouped P m) J

structure Side (h : Reported ν p P κ δ) (h' : Reported ν p' O κ δ)
    (hh : Homogeneous p) (hh' : Homogeneous p') (hk : K.push p = p')
    (J : Word A m → Law U) (b : U → A) (k : ℕ) (d M : ℝ) (f : Payment (Word A m × U)) : Prop where
  output : Reads (Hidden P m J) O (b ∘ Prod.snd)
  paid : Pays ν (grouped P m) O Prod.fst (b ∘ Prod.snd) f
  price : Priced h' hh' (Hidden P m J) (b ∘ Prod.snd) k d M f
    (summed p' (Tier.fixed ν p' O) - advance hh h.entries_pos hk (summed p (Tier.fixed ν p P)))

theorem paired (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {m : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (r : Route A (Word A m)),
      r.kernel = Meet.Terminal.rule hc 0 →
      ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (_ : MeasurableSpace U)
        (_ : MeasurableSingletonClass U) (J : Word A m → Law U) (b : U → A),
      (∀ w (g : A → ℝ), (J w).mean (g ∘ b) = (Meet.Terminal.rule hc 0 w).mean g) ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k → ∀ B : ℕ → ℝ, (∀ j, 0 ≤ B j) →
      ∃ d > (0:ℝ), ∃ M > (0:ℝ),
      ∀ {L N : ℕ} {P : Sensor A 0 L} {Q : Sensor A 0 N} {O : Sensor A 0 (combine m L)}
        {R : Sensor A 0 (combine m N)} {p p' q q' : Letters A} {δ : ℝ}
        (h : Reported ν p P κ δ) (h' : Reported ν p' O κ δ)
        (g : Reported ν q Q κ δ) (g' : Reported ν q' R κ δ)
        (hp : Homogeneous p) (hp' : Homogeneous p') (hq : Homogeneous q) (hq' : Homogeneous q')
        (hk : K.push p = p') (hl : K.push q = q'),
        δ ≤ δ₀ → 1 ≤ L → 1 ≤ N → Tamed ν B L → Tamed ν B (combine m L) →
        Tamed ν B N → Tamed ν B (combine m N) →
        O = coarse (grouped P m) (Meet.Terminal.rule hc 0) →
        R = coarse (grouped Q m) (Meet.Terminal.rule hc 0) →
        Suitable r (grouped P m) κ δ → Suitable r (grouped Q m) κ δ →
        ∃ f g₀ : Payment (Word A m × U),
          Total ν (Hidden P m J) (Hidden Q m J) (b ∘ Prod.snd) κ δ r.length f g₀ ∧
          Side h h' hp hp' hk J b (2*k) d M f ∧ Side g g' hq hq' hl J b (2*k) d M g₀ := by
  obtain ⟨δ₁,hδ₁,hs⟩ := settle hν
  obtain ⟨δ₂,hδ₂,ht⟩ := priced_step hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ m K hc r hr
  obtain ⟨U,_,_,_,_,J,b,hb,hw⟩ := realize r
  rw [hr] at hb
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,J,b,hb,?_⟩
  intro κ hκ hκ' k hk B hB
  obtain ⟨d,hd,M,hM,hs⟩ := hs κ hκ hκ' k hk
  obtain ⟨e,he,H,hH,ht⟩ := ht κ hκ hκ' k hk m B hB
  refine ⟨min d e,lt_min hd he,r.length*M+H,by positivity,?_⟩
  intro L N P Q O R p p' q q' δ h h' g g' hp hp' hq hq' hu hv hδ hL hN htL htL' htN htN' ho hr' sp sq
  have ho₁ := reads_last hb (grouped P m)
  have ho₂ := reads_last hb (grouped Q m)
  rw [← ho] at ho₁
  rw [← hr'] at ho₂
  have h₁ : O = coarse (grouped P m) r.kernel := by rw [hr,ho]
  have h₂ : R = coarse (grouped Q m) r.kernel := by rw [hr,hr']
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨f,g₀,hfg,hf,hg⟩ := hs h' g' hp' hq' ho₁ ho₂ e₁ (hw _ _) h₁ h₂ sp sq
  rw [hr] at hf hg
  refine ⟨f,g₀,hfg,⟨ho₁,hf.1,?_⟩,⟨ho₂,hg.1,?_⟩⟩
  · rw [Tier.fixed_eq h,Tier.fixed_eq h']
    exact ht h' h hp' hp hc hu (under_channel ho) e₂ hL htL htL' hf
  · rw [Tier.fixed_eq g,Tier.fixed_eq g']
    exact ht g' g hq' hq hc hv (under_channel hr') e₂ hN htN htN' hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
