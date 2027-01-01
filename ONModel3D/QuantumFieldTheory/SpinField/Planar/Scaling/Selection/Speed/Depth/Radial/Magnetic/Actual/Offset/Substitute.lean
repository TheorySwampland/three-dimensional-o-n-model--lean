module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Restore
import Mathlib.Tactic.Ring

/-! The restored estimates hold at all sections and so can
be composed with any controlled substitution there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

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
variable {b t B : ℕ} {L : ℕ → ℕ}

theorem along {P : ℕ → Prop}
    (h : ∀ᶠ k in sections l w J, P (row k)) (i : ℕ → ℤ) :
    ∀ᶠ s in l, P (Row.index w J s (i s)) :=
  (sections_iff (P := fun _ j => P j)).mp h i

theorem Bound.slow (ha : PositiveScale l a) (i : ℕ → ℤ)
    (h : Bound (sections l w J) (fun k => length a (base k)) (fun k => z (row k))
      (fun k => S (row k)) (fun k => F (row k)) k t b)
    (hR : ∀ᶠ s in l, (R s:ℝ) ≤ exp (B*window a s))
    (hS : ∀ᶠ s in l, R s ≤ S (Row.index w J s (i s)))
    (hf : ∀ᶠ s in l, Based (z (Row.index w J s (i s))) t b B (length a s) (f s)) :
    Slow l a (fun s => functional F (fun s => Row.index w J s (i s)) R f s k) := by
  intro δ hδ
  let P (s j : ℕ) := ∀ N ≤ S j, (N:ℝ) ≤ gain B (length a s) →
    ∀ f : Reverse.Test A N, Based (z j) t b B (length a s) f →
    ‖(evaluate N f).compContinuousMultilinearMap ((F j).terms k)‖ ≤ gain (δ/2) (length a s)
  have he := (sections_iff (l := l) (w := w) (J := J) (P := P)).mp
    (h B (δ/2) (half_pos hδ)) i
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [he,hR,hS,hf,length_bound ha] with s he hR hS hf hl
  have hm := hR.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.le_ceil (window a s)) (Nat.cast_nonneg _)))
  rw [Meet.rate,neg_neg]
  refine (he _ hS hm _ hf).trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left hl (half_pos hδ).le).trans_eq (by ring)

omit [Nonempty A] in
theorem select (ha : PositiveScale l a)
    (z : ℕ → ℤ → Letters A) (t b B : ℕ)
    {P : ℕ → ℤ → ∀ M : ℕ, Reverse.Test A M → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, (∀ᶠ s in l, (L s:ℝ) ≤ exp (B*window a s)) →
      ∀ f : ∀ s, Reverse.Test A (L s),
      (∀ᶠ s in l, Based (z s (i.val s)) t b B (length a s) (f s)) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ exp (B*window a s) →
    ∀ f : Reverse.Test A M, Based (z s i) t b B (length a s) f → P s i M f := by
  have sel (s : ℕ) (i : ℤ) (M : ℕ) : ∃ f : Reverse.Test A M, Based (z s i) t b B (length a s) f ∧
      (P s i M f → ∀ g, Based (z s i) t b B (length a s) g → P s i M g) := by
    by_cases bad : ∃ f, Based (z s i) t b B (length a s) f ∧ ¬ P s i M f
    · obtain ⟨f,hf,hb⟩ := bad
      exact ⟨f,hf,fun hp => (hb hp).elim⟩
    exact ⟨0,Or.inl rfl,
      fun _ g hg => Classical.byContradiction fun hh => bad ⟨g,hg,hh⟩⟩
  choose F hF using sel
  have hu := Integrability.broad_uniform (A := A) (P := fun s i M _ => P s i M (F s i M)) ha B
    (fun i L hL _ _ => h i L hL (fun s => F s (i.val s) (L s)) (.of_forall fun s => (hF s _ _).1))
  filter_upwards [hu] with s hs i hi M hm
  exact (hF s i M).2 (hs i hi M hm 0 (fun x => by simp))




end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
