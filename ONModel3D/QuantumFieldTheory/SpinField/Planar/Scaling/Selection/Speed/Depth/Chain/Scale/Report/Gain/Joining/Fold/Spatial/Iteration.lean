module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Approx
import Mathlib.Tactic.Positivity

/-! A prediction keeps its previous error with coefficient one. Integrate the size
and error inequalities separately over the available number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

variable {t : ℕ} {u : ℕ → Letters A} {hn : n ≤ N} {F : ℕ → Test A N}

theorem iterate {L : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hL : D + N*H ≤ L)
    (h₀ : Approx (u 0) hn R r D 0 (F 0))
    (hstep : ∀ i < t, ∀ X Y, Approx (u i) hn R r X Y (F i) →
      Approx (u (i+1)) hn R r (X+H) (Y+B*X+E) (F (i+1)))
    (ht : t ≤ N) :
    Approx (u t) hn R r L (N*(B*L+E)) (F t) := by
  have hL' : 0 ≤ L := le_trans (by positivity) hL
  have ha (i : ℕ) (hi : i ≤ t) :
      Approx (u i) hn R r (D+i*H) (i*(B*L+E)) (F i) := by
    induction i with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using h₀
    | succ i ih =>
      have hl : D+i*H ≤ L := (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le (hi.trans ht))) hH)).trans hL
      refine (hstep i hi _ _ (ih (Nat.le_of_succ_le hi))).mono le_rfl le_rfl ?_ ?_
      · rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hl hB) le_rfl)
  exact (ha t le_rfl).mono le_rfl le_rfl
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hH)).trans hL)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
