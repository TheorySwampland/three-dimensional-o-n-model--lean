module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Broad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Substitute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single polynomial loss covers all coefficients needed
for a fixed formal composition. -/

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



open Real (exp)
variable {b t : ℕ}

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem broad_select [MeasurableSingletonClass A] (ha : PositiveScale l a)
    (z : ℕ → ℤ → Letters A) (t b B : ℕ)
    {P : ℕ → ℤ → ∀ M : ℕ, Reverse.Test A M → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, (∀ᶠ s in l, (L s:ℝ) ≤ exp (B*window a s)) →
      ∀ f : ∀ s, Reverse.Test A (L s),
      (∀ᶠ s in l, Allowed (z s (i.val s)) t b (f s)) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ exp (B*window a s) →
    ∀ f : Reverse.Test A M, Allowed (z s i) t b f → P s i M f := by
  have sel (s : ℕ) (i : ℤ) (M : ℕ) : ∃ f : Reverse.Test A M, Allowed (z s i) t b f ∧
      (P s i M f → ∀ g, Allowed (z s i) t b g → P s i M g) := by
    by_cases bad : ∃ f, Allowed (z s i) t b f ∧ ¬ P s i M f
    · obtain ⟨f,hf,hb⟩ := bad
      exact ⟨f,hf,fun hp => (hb hp).elim⟩
    exact ⟨0,Allowed.zero _ _ _ _,
      fun _ g hg => Classical.byContradiction fun hh => bad ⟨g,hg,hh⟩⟩
  choose F hF using sel
  have hu := broad_uniform (A := A) (P := fun s i M _ => P s i M (F s i M)) ha B
    (fun i L hL _ _ => h i L hL (fun s => F s (i.val s) (L s)) (.of_forall fun s => (hF s _ _).1))
  filter_upwards [hu] with s hs i hi M hm
  exact (hF s i M).2 (hs i hi M hm 0 (fun x => by simp))



omit [MeasurableSpace A] [BorelSpace A] in
theorem scaled (N : ℕ) (f : Reverse.Test A N) (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) (Test.Dual A)) :
    (evaluate N (c • f)).compContinuousMultilinearMap T =
      c • (evaluate N f).compContinuousMultilinearMap T := by
  apply ContinuousMultilinearMap.ext
  intro v
  change T v ((Test.tests A).expand (box N) (c • f)) = c • T v ((Test.tests A).expand (box N) f)
  rw [← map_smul]
  simp only [Tests.expand,Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul]

theorem rate (h : ∀ j ≤ k, Rated g z S F j t b) :
    ∃ D : ℕ, ∀ j ≤ k, ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ N ≤ S s, ∀ f : Reverse.Test A N,
      Allowed (z s) t b f →
      ‖(evaluate N f).compContinuousMultilinearMap ((F s).terms j)‖ ≤ C*(1+(N:ℝ))^D := by
  induction k with
  | zero =>
    obtain ⟨d,C,hC,he⟩ := h 0 le_rfl
    refine ⟨d,fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨C,hC,he⟩
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    obtain ⟨e,C,hC,he⟩ := h _ le_rfl
    refine ⟨max d e,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hu
    · refine ⟨C,hC,?_⟩
      filter_upwards [he] with s hs N hN f hf
      exact (hs _ hN f hf).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)) hC)
    obtain ⟨B,hB,hb⟩ := hd j (Nat.le_of_lt_succ hu)
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with s hs N hN f hf
    exact (hs _ hN f hf).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_left _ _)) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
