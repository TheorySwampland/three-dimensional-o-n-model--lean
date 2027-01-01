module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Slow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control each reparametrized layer using the same fixed sampling grid that builds the actual jet, including the empty grid at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field

open Finset PowerSeries WordJet Marginal Reference
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Actual.Update (Layers)
open Word.Arm (Sampling)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i j k m n N : ℕ} (u : ∀ i, Sampling X (i+1)) (V : ℕ → X → Layers A)
    (R : FormalMultilinearSeries ℝ X X)

def number (u : ∀ i, Sampling X (i+1)) (k : ℕ) :=
  ∑ i ∈ range k, ((u i).n:ℝ)

theorem number_nonneg (k : ℕ) : 0 ≤ number u k := sum_nonneg (fun _ _ => Nat.cast_nonneg _)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {d M C : ℝ} {r : ℕ}

theorem decays (hk : 1 ≤ r) (hM : 0 ≤ M) (x : X)
    (hV : ∀ i < k, ∀ y, ‖y‖ ≤ 1 → Decays q r d M (V i y))
    (h : ∀ i < k, ∀ h : Fin (u i).n,
      |(spike u i h).comp R (j+1) (fun _ => x)| ≤ C) :
    Decays q r d (number u k * (C*M)) (change u V R k x j) := by
  have he (i : ℕ) (hi : i ∈ range k) (t : Fin (u i).n) (_ : t ∈ univ) :=
    ((hV i (mem_range.mp hi) _ ((u i).small t)).scale
      ((spike u i t).comp R (j+1) (fun _ => x))).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right (h i (mem_range.mp hi) t) hM)
  have hg (i : ℕ) (hi : i ∈ range k) := Decays.sum (S := univ)
    (D := fun _ : Fin (u i).n => C*M)
    (f := fun t => (spike u i t).comp R (j+1) (fun _ => x) • V i ((u i).point t))
    (he i hi) hk
  unfold change number
  rw [sum_mul]
  refine Decays.sum (D := fun i => ((u i).n:ℝ)*(C*M)) ?_ hk
  intro i hi
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hg i hi

open Meet.Green (discount)
open Real (exp)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem fee (k B : ℕ) (hM : 1 ≤ M) {L : ℝ} (hL : 1 ≤ L)
    {z : ℤ} (hz : (z.natAbs:ℝ) ≤ B * L) :
    number u k * (exp L * (M*discount 1 z)) ≤ exp ((number u k + 1 + M + B)*L) := by
  have hu := number_nonneg u k
  have hm := zero_lt_one.trans_le hM
  have ha (x : ℝ) (hx : 0 ≤ x) : x ≤ exp (x*L) :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((Real.add_one_le_exp x).trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hx hL)))
  unfold discount
  rw [one_mul]
  refine le_trans (mul_le_mul (ha _ hu)
    (mul_le_mul_of_nonneg_left (mul_le_mul (ha _ hm.le) (Real.exp_le_exp.mpr hz)
      (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg exp (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field
end
