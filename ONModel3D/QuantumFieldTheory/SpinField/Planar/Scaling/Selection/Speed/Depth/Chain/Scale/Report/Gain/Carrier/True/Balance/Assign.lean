module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Assigned
import Mathlib.Tactic.Positivity

/-! Both ends of the physical comparison now have the prescribed
lexicographic source before changing the disclosure order. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Schedule (lex)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tier (Slim Glides fixed)
open Real (exp)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] {m k N : ℕ} {K : Channel (width m) A} {κ δ d D e E : ℝ}
    {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ} {r : Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}

theorem assign (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ),
    ∀ {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
      {m : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      {r : Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U},
    Track A r J b G → r.kernel = Meet.Terminal.rule hc 0 →
    ∀ ε > (0:ℝ), ε ≤ 1 → ∀ k : ℕ, 0 < k → ∀ B : ℕ → ℝ, (∀ i, 0 ≤ B i) →
    ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∀ {κ δ : ℝ}, ε ≤ κ → δ ≤ δ₀ →
    ∀ (s : Update ν hc κ δ B), Suitable r (grouped s.P m) ε δ →
      Assigned s r (2*k) d D := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := ledger hν
  obtain ⟨δ₂,hδ₂,h₂⟩ := priced_step hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A U _ _ _ _ _ _ _ _ m K hc r J b G t hr ε hε hε' k hk B hB
  obtain ⟨d,hd,D,hD,h₁⟩ := h₁ ε hε hε' k hk
  obtain ⟨e,he,E,hE,h₂⟩ := h₂ ε hε hε' k hk m B hB
  refine ⟨min d e,lt_min hd he,r.length*D+E,by positivity,?_⟩
  intro κ δ hκ hδ s h
  let hb := Tier.reported_mono s.base hε hκ le_rfl
  let ht := Tier.reported_mono s.top hε hκ le_rfl
  have ha : Reads (Hidden s.P m J) (Hidden s.P m J) id := fun _ _ _ => rfl
  have ho : s.O = coarse (grouped s.P m) r.kernel := by rw [hr,s.coarsen]
  obtain ⟨f,a,hf,ha⟩ := h₁ ht s.hh' (hδ.trans (min_le_left _ _)) t ha ho h
  rw [hr] at hf
  have hp := h₂ ht hb s.hh' s.hh hc s.push (under_channel s.coarsen)
    (hδ.trans (min_le_right _ _)) s.positive s.tame s.next hf
  obtain ⟨X,Y,hxy,hX,hY,hN⟩ := hp
  refine ⟨X,Y,?_,hX,hY,fun N hn => ⟨a,?_⟩⟩
  · rw [Tier.fixed_eq hb,Tier.fixed_eq ht]
    exact hxy
  rw [← t.expense s hr f a ha N]
  exact hN N hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
