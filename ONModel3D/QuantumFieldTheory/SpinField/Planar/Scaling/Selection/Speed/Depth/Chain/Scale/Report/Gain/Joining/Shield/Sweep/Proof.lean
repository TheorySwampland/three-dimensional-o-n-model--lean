module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Rule
import Mathlib.Tactic.Linarith

/-! Induct on unseen tasks. The comparison is proved
for each endpoint test separately, with no measurable selection
of the order of visiting tasks. -/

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

theorem Control.compare (hw : Control θ W) (hj : ∀ i, Bounded (J i))
    (hs : ∀ s, fail s → Secures F W s)
    (hf : Bounded f) (ha : Reads a f) {live : Live T Ω}
    (hr : ∀ s, ∀ (u v : Measure Ω), IsProbabilityMeasure u → IsProbabilityMeasure v →
      live s u v → Move live fail J a θ s u v) :
    ∀ s, ∀ (u v : Measure Ω), IsProbabilityMeasure u → IsProbabilityMeasure v → live s u v →
      gap u v (fun x => f x - alarm F J x) (fun y => f y + alarm F J y) ≤ W s := by
  intro s
  have hb := bounded_alarm hj F
  obtain ⟨hf₁,hf₂⟩ := adjusted hf hb
  generalize hn : left s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro u v hu hv h
    subst n
    have onward (i : T) (hi : s i = .fresh) (m : Status) (hm : m ≠ .fresh)
        {p q : Measure Ω} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
        (h' : live (update s i m) p q) :=
      ih _ (advance hi hm) _ rfl p q inferInstance inferInstance h'
    cases hr s u v hu hv h with
    | ended he =>
      rw [subtract hf hb]
      have h₀ : gap u v f f ≤ 0 := sub_le_iff_le_add'.mpr (he _ hf ha)
      exact (sub_le_self _ (integral_nonneg hb.lower)).trans
        ((sub_le_self _ (integral_nonneg hb.lower)).trans (h₀.trans (hw.nonneg _)))
    | stopped he hx =>
      rw [subtract hf hb]
      linarith only [full_loss (μ := u) (ν := v) hf, (hs s he).total hx (hw.nonneg _) hj]
    | single i P Q hi he hq equal other =>
      exact hw.one_step hi he hq hf₁ hf₂
        (fun x => onward i hi .agree (by decide) (equal x))
        (fun x y => onward i hi .first (by decide) (other x y))
    | bulk i P Q hi he hp seen =>
      refine hw.box_step hi he (hj i) hp hf₁ hf₂ ?_
      filter_upwards [seen] with x hx
      filter_upwards [hx] with y hy
      by_cases hz : J i x = 0 ∧ J i y = 0
      · rw [ite_eq_left hz] at hy
        exact ⟨onward i hi .second (by decide) hy,fun hp =>
          (hp.elim (fun h => h hz.1) (fun h => h hz.2)).elim⟩
      rw [ite_eq_right hz] at hy
      have ht := onward i hi .hit (by decide) hy
      exact ⟨ht.trans (hw.second _ _ hi),fun _ => ht⟩

theorem Control.cross [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hw : Control θ W) (hj : ∀ i, Bounded (J i)) (hs : ∀ s, fail s → Secures F W s)
    (h₀ : W (start T) ≤ δ) (hr : Runs fail J a θ μ ν) :
    Cross μ ν a δ F J := by
  obtain ⟨live,h,h'⟩ := hr
  intro f hf ha
  have hu := hw.compare hj hs hf ha h' _ μ ν inferInstance inferInstance h
  rw [subtract hf (bounded_alarm hj F),gap] at hu
  linarith only [hu,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
