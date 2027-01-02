module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Segment
import Mathlib.Tactic.Linarith

/-! Move two colors through a common ring. Besides all exterior tests, record the moment obtained by multiplying by a fresh test of that ring's own output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet TreeJet
open scoped Classical
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site}
    {Q : Model (↥S → A)} {Y T : Ring A S}
    {k n : ℕ} {r δ η χ ω M K H B : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}
    {f g : Fin 2 → Y.Out → Direction} {f' g' : Fin 2 → T.Out → Direction}

structure Trial (Q : Model (↥S → A)) (k : ℕ) (r η : ℝ) (Y : Ring A S)
    (X : Fin 2 → (↥S → A) → Direction) (f : Fin 2 → Y.Out → Direction) (K : ℝ) : Prop where
  colors : Expense.Colored Y.action k f
  tested : ∀ i, Prediction Q k r Y.region Y.kernel (X i) (f i) K (η*K)

structure Forecast (Q : Model (↥S → A)) (k : ℕ) (r η : ℝ) (Y : Ring A S)
    (X : Fin 2 → (↥S → A) → Direction) (f : Fin 2 → Y.Out → Direction) (K : ℝ)
    : Prop extends Trial Q k r η Y X f K where
  own : ∀ i, Wedge.Matches Q Y.kernel k r (f i)
    (fun a => Q.law (X i * report Y.kernel a)) (η*K)

theorem Trial.raise (h : Trial Q k r η Y X f K) (he : 0 ≤ η) (hb : K ≤ B) :
    Trial Q k r η Y X f B :=
  ⟨h.colors,fun i => (h.tested i).mono (Set.Subset.refl _) hb (mul_le_mul_of_nonneg_left hb he)⟩

theorem Forecast.raise (h : Forecast Q k r η Y X f K) (he : 0 ≤ η) (hb : K ≤ B) :
    Forecast Q k r η Y X f B :=
  ⟨h.toTrial.raise he hb,fun i a ha => (h.own i a ha).trans (mul_le_mul_of_nonneg_left hb he)⟩

def next (Q : Model (↥S → A)) (k : ℕ) (r δ : ℝ) (Y T : Ring A S)
    (f : Fin 2 → Y.Out → Direction) :=
  fun i => Q.predict T.kernel Y.kernel k r δ (f i)

theorem Segment.advance (h : Segment Q k r δ η Y T χ ω M)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hf : Trial Q k r η Y X f K) :
    Forecast Q k r η T X (next Q k r δ Y T f) (3*K) := by
  have hK := (hf.tested 0).link.left.nonneg
  have hm : η*K+η*K ≤ η*(3*K) := by linarith only [mul_nonneg he hK]
  refine ⟨⟨h.colors f hf.colors,fun i => ?_⟩,?_⟩
  · exact (((hf.tested i).mono h.nested le_rfl le_rfl).advance h.pass hd hu he).mono
      (Set.Subset.refl _) le_rfl hm
  intro i a ha
  have h₁ := (hf.tested i).link.test disjoint_compl_right (h.outside.guard a zero_le_one ha)
  rw [mul_one] at h₁
  have h₂ := Expense.test_difference ha zero_le_one
    (Expense.self_error h.self (hf.tested i).bound hK)
  rw [mul_one] at h₂
  rw [← sub_add_sub_cancel _ (Q.law (report Y.kernel (f i)*report T.kernel a)) _]
  refine (map_add_le_add ..).trans ((add_le_add h₁ ?_).trans hm)
  rw [Expense.tested,Expense.scored]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
