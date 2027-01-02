module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Reading
import Mathlib.Tactic.Ring

/-! The signed covariance is unchanged by exactly the scalar subtracted by the physical centering operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

open Recovery.Letter (Word)
open Actual.Ancestor
open Actual.Reverse (Row Test lift)
open Posterior (crop)
variable {A : Type} [Fintype A] {s r : ℕ} {hn : r ≤ s}
    {R : Row A s} {P : E → ℕ → Row A s} {U : ℝ → Row A s}
    {G₀ : E → Word A r → Direction} {V : ℝ → Test A r}

theorem offset (R : Row A s) (P : ℕ → Row A s) (hn : r ≤ s) (f : Test A r)
    (g h : Word A r → Direction) (a : Direction) (he : ∀ z, h z = g z - a) :
    Insert.pair (fun v => Advance.weighted R P (crop hn v)) f h =
      Insert.pair (fun v => Advance.weighted R P (crop hn v)) f g := by
  let U := fun v => Advance.weighted R P (crop hn v)
  have hl (v w : Word A r → Direction) :
      U (fun z => v z - a*w z) = U v - a*U w := by
    simp only [U,Advance.weighted,crop,Function.comp_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hh : U h = U g - a*U (fun _ => 1) := by
    rw [← hl,funext he]
    simp only [mul_one]
  have hv : U (fun z => h z*C (f z)) = U (fun z => g z*C (f z)) - a*U (fun z => C (f z)) := by
    rw [← hl]
    simp only [he,sub_mul]
  change Insert.pair U f h = Insert.pair U f g
  rw [Insert.pair,Insert.pair,hh,hv]
  ring

open Actual.Jet (Fields Laws)
open Meet.Reading (Hilbert positive)
open Reference
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ : ℝ} {q : ℕ → ℕ → Letters A} {S : ℕ → ℕ} {r' : ℕ}

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem centered (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A E S) (V : Fields E q) (s : ℕ) (x : E) (i : ℕ)
    (hn : r ≤ S s) (hu : r' ≤ r) (f : Test A r) :
    Insert.pair (Advance.panel_read hκ hq F s x i hn) f
      (crop hu (Cell.value hκ hq (Center.corrected hκ hq F V) s x i r')) =
    Insert.pair (Advance.panel_read hκ hq F s x i hn) f
      (crop hu (Cell.value hκ hq V s x i r')) := by
  refine offset _ _ hn _ _ _ (PowerSeries.mk fun n => Center.scalar hκ hq F V s x n i) ?_
  intro z
  ext j
  simp only [crop,Function.comp_apply,Cell.value,coeff_mk,map_sub,Center.corrected_eq,
    map_smul,Center.observe_one,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
