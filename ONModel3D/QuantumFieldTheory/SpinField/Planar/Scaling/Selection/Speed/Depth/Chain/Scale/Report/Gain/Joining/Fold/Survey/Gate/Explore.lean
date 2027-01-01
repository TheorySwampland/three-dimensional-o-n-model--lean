module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Kept
import Mathlib.Tactic.Linarith

/-! The first alarm remains on the trial that supplied the target observable. This allows subsequent conditioning on other locations of that trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test)
open Frontier (Bounded Reads Compare Cross alarm bounded_alarm triggered mem_triggered)
open scoped Classical ProbabilityTheory

variable {T Ω A : Type} [MeasurableSpace Ω] {s : State T} {i : T}
    {θ δ : ℝ} {W : State T → ℝ} {μ ν : Measure Ω} {f g : Ω → ℝ}
    {P Q : Kernel Ω Ω} {J : T → Ω → ℝ} {a : Ω → A} {F : Finset (Finset T)}

variable [Fintype T] {fail : State T → Prop}

theorem Control.explore (hw : Control θ W) (hj : ∀ i, Bounded (J i))
    (hs : ∀ s, fail s → Secures F W s)
    (hf : Bounded f) (ha : Reads a f) {live : Live T Ω}
    (hr : ∀ s, ∀ (u v : Measure Ω), IsProbabilityMeasure u → IsProbabilityMeasure v →
      live s u v → Move live fail J a θ s u v) :
    ∀ s, ∀ (u v : Measure Ω), IsProbabilityMeasure u → IsProbabilityMeasure v → live s u v →
      gap u v (kept f (alarm F J)) (fun y => f y + alarm F J y) ≤ W s := by
  have hb := bounded_alarm hj F
  have hk := kept_bounded hf hb
  have ht : Test (kept f (alarm F J)) 1 :=
    ⟨hk.measurable,fun x => (abs_of_nonneg (hk.lower x)).trans_le (hk.upper x)⟩
  have hu := (adjusted hf hb).2
  intro s
  generalize hn : left s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro u v h₁ h₂ h
    subst n
    have advance_at (i : T) (hi : s i = .fresh) (m : Status) (hm : m ≠ .fresh)
        {p q : Measure Ω} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
        (h' : live (update s i m) p q) :=
      ih _ (advance hi hm) _ rfl p q inferInstance inferInstance h'
    cases hr s u v h₁ h₂ h with
    | ended he => exact (kept_compare hf hb ha he).trans (hw.nonneg s)
    | stopped he hx =>
      exact (kept_loss hf hb).trans (by linarith only [(hs s he).total hx (hw.nonneg s) hj])
    | single i P Q hi he hq equal other =>
      exact hw.one_step hi he hq ht hu
        (fun x => advance_at i hi .agree (by decide) (equal x))
        (fun x y => advance_at i hi .first (by decide) (other x y))
    | bulk i P Q hi he hp seen =>
      refine hw.box_step hi he (hj i) hp ht hu ?_
      filter_upwards [seen] with x hx
      filter_upwards [hx] with y hy
      by_cases hz : J i x = 0 ∧ J i y = 0
      · rw [ite_eq_left hz] at hy
        exact ⟨advance_at i hi .second (by decide) hy,fun h =>
          (h.elim (fun z => z hz.1) (fun z => z hz.2)).elim⟩
      rw [ite_eq_right hz] at hy
      have hi' := advance_at i hi .hit (by decide) hy
      exact ⟨hi'.trans (hw.second _ _ hi),fun _ => hi'⟩

variable {K : ℕ} {D ρ q ε : ℝ} {ok : Finset T → Prop}

theorem Census.kept_estimate [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : Census K D ρ δ ok) (hr : Rate K θ D ρ q) (hj : ∀ i, Bounded (J i))
    (hs : Runs c.fail J a θ μ ν) (hf : Bounded f) (ha : Reads a f) :
    (∫ x, kept f (alarm c.lists J) x ∂μ) ≤
      δ + (∫ x, f x ∂ν) + ∫ x, alarm c.lists J x ∂ν := by
  obtain ⟨live,h,h'⟩ := hs
  have he := (charge_control hr.threshold c.family K).explore (F := c.lists)
    (fail := c.fail) hj (fun _ h => Covered.secures h hr.threshold) hf ha
    h' _ μ ν inferInstance inferInstance h
  rw [gap,integral_add (hf.integrable _) ((bounded_alarm hj _).integrable _)] at he
  linarith only [he,(hr.start c.family).trans c.bound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
