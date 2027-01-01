module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Formal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponentially accurate linear observations of finitely many
orders remain accurate after a controlled substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}

open Asymptotics Real
variable {d : ℕ → Test.Dual A →L[ℝ] ℝ}
    {p : ℕ → FormalMultilinearSeries ℝ X X}

def precision (M : ℕ) := -((M:ℝ)+1)

omit [MeasurableSpace A] [BorelSpace A] in
theorem scale_norm (D : Test.Dual A →L[ℝ] ℝ) (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) (Test.Dual A)) :
    ‖(c • D).compContinuousMultilinearMap T‖ = ‖c‖*‖D.compContinuousMultilinearMap T‖ := by
  have h : (c • D).compContinuousMultilinearMap T = c • D.compContinuousMultilinearMap T :=
    ContinuousMultilinearMap.ext fun _ => rfl
  rw [h,norm_smul]

omit [MeasurableSpace A] [BorelSpace A] in
theorem compose (ha : PositiveScale l a) (hp : Controlled l a p)
    (h : ∀ᶠ s in l, cheap n (gain (precision M) (length a s)) (F s) (d s)) :
    ∀ᶠ s in l, ‖(d s).compContinuousMultilinearMap ((F s).terms.comp (p s) n)‖ ≤ a s^M := by
  let c := fun s => exp (((M:ℝ)+1)*window a s)
  let v := fun s => ((c s) • d s).compFormalMultilinearSeries (F s).terms
  have hv (k : ℕ) (hk : k ≤ n) : Slow l a (fun s => v s k) := by
    intro δ hδ
    refine IsBigO.trans ?_ (Taylor.slow_const ha 1 δ hδ)
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [h] with s hs
    change ‖(c s • d s).compContinuousMultilinearMap ((F s).terms k)‖ ≤ 1
    rw [scale_norm,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hs _ hk) (exp_pos _).le).trans ?_
    rw [gain,← exp_add,exp_le_one_iff,precision,neg_mul]
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  have he := Window.slow_exp ha (Window.composition ha hp hv).norm one_pos
  filter_upwards [he,ha.pos] with s hs ha
  unfold v at hs
  rw [Meet.Green.observe_comp,scale_norm,Real.norm_of_nonneg (exp_pos _).le] at hs
  refine (mul_le_mul_iff_right₀ (show 0 < c s from exp_pos _)).mp (hs.trans ?_)
  unfold c
  rw [← Real.exp_log (pow_pos ha M),← exp_add,exp_le_exp,Real.log_pow,window]
  linarith only [Nat.cast_nonneg (α := ℝ) M]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
