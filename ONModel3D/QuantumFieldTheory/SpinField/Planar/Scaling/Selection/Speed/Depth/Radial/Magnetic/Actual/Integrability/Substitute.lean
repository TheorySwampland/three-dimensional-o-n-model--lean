module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Coefficient
import Mathlib.Tactic.Positivity

/-! Substitution preserves the normalized test bound throughout
the logarithmic visit, uniformly over the truncation levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Window
open Reverse (normAt normAt_nonneg normAt_mono)
open Word.Arm (Sampling)

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A} {M d : ℕ}
    {u : ∀ k, Sampling X (k+1)}


variable {b t : ℕ}

theorem Rated.slow (ha : PositiveScale l a) (h : Rated g z S F k t b)
    {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : Slow l a (fun s => (R s:ℝ)))
    (hS : ∀ᶠ s in l, R s ≤ S (j s))
    (hf : ∀ᶠ s in l, Allowed (z (j s)) t b (f s)) :
    Slow l a (fun s => functional F j R f s k) := by
  obtain ⟨d,C,hC,hh⟩ := h
  have hc := (slow_const ha C).mul (slow_pow ha (slow_add (slow_const ha 1) hR) d)
  intro δ hδ
  refine IsBigO.trans ?_ (hc δ hδ)
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hj.eventually hh,hS,hf] with s hs hs' hf
  exact hs _ hs' _ hf

theorem substitute (ha : PositiveScale l a)
    (h : ∀ j ≤ k, Rated g z S F j t b)
    {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : Slow l a (fun s => (R s:ℝ)))
    (hS : ∀ᶠ s in l, R s ≤ S (j s))
    (hf : ∀ᶠ s in l, Allowed (z (j s)) t b (f s))
    {p : ℕ → FormalMultilinearSeries ℝ X X} (hp : Controlled l a p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in l, ‖(functional F j R f s).comp (p s) k‖ ≤ Real.exp (δ*window a s) :=
  slow_exp ha (composition ha hp (fun i hi => (h i hi).slow ha hj hR hS hf)).norm hδ

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem select [MeasurableSingletonClass A] (ha : PositiveScale l a)
    (z : ℕ → ℤ → Letters A) (t b : ℕ)
    {P : ℕ → ℤ → ∀ M : ℕ, Reverse.Test A M → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, Slow l a (fun s => (L s:ℝ)) →
      ∀ f : ∀ s, Reverse.Test A (L s),
      (∀ᶠ s in l, Allowed (z s (i.val s)) t b (f s)) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) (B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ window a s^B →
    ∀ f : Reverse.Test A M, Allowed (z s i) t b f → P s i M f := by
  have sel (s : ℕ) (i : ℤ) (M : ℕ) : ∃ f : Reverse.Test A M, Allowed (z s i) t b f ∧
      (P s i M f → ∀ g, Allowed (z s i) t b g → P s i M g) := by
    by_cases bad : ∃ f, Allowed (z s i) t b f ∧ ¬ P s i M f
    · obtain ⟨f,hf,hb⟩ := bad
      exact ⟨f,hf,fun hp => (hb hp).elim⟩
    exact ⟨0,Allowed.zero _ _ _ _,
      fun _ g hg => Classical.byContradiction fun hh => bad ⟨g,hg,hh⟩⟩
  choose F hF using sel
  have hu := Window.uniform (A := A) (P := fun s i M _ => P s i M (F s i M)) ha
    (fun i L hL _ _ => h i L hL (fun s => F s (i.val s) (L s)) (.of_forall fun s => (hF s _ _).1)) B
  filter_upwards [hu] with s hs i hi M hm
  exact (hF s i M).2 (hs i hi M hm 0 (fun x => by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
