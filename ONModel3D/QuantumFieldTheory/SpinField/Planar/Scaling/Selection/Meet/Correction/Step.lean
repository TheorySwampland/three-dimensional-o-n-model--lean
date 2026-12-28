module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Panel
import Mathlib.Tactic.Positivity

/-! The corrected law at the next layer reads the Taylor polynomial
of the reverse transition. Only the genuine conditional mean is
tested in the changed law. The error polynomial is paid for in the
reference law, before any change of measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping MeasureTheory Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : Reading.Tests A E} {D : Reading.Tests A F} {J : Reading.Tests A G}
    {p q p' q' : Letters A} (P : Sample B p) (Q : Sample D q)
    {b : ℕ} {K : Channel b A} {S V : Finset Site} (h : K.support S ⊆ V)

def conditional (f : (↥V → A) → ℝ) (y : ↥S → A) :=
  ((Taylor.table p P.positive V).posterior (Taylor.kernel h) y).mean f

def polynomial (p : Letters A) (n : ℕ) (f : (↥V → A) → ℝ) (y : ↥S → A) :=
  WordJet.read n (Taylor.fine Q h p y f)

theorem expectation (hp : K.push p = p') (f : (↥V → A) → ℝ) :
    (∑ y, entries p' S y * conditional P h f y) = ∑ x, entries p V x * f x := by
  rw [← hp,← Taylor.push_mean h P.positive]
  exact (Taylor.table p P.positive V).posterior_average (Taylor.kernel h) f

theorem bounded {f : (↥V → A) → ℝ} (hf : ∀ x, |f x| ≤ 1) (y : ↥S → A) :
    |conditional P h f y| ≤ 1 :=
  ((Taylor.table p P.positive V).posterior (Taylor.kernel h) y).abs_mean_bound hf

theorem error (hq : K.push q = q') (n : ℕ) (f : (↥V → A) → ℝ) :
    (∑ y, entries q' S y * (conditional P h f - polynomial Q h p (n+1) f) y ^ 2) ≤
      Taylor.remainder P Q h n 2 (fun _ => f) := by
  rw [← hq,Taylor.remainder]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [Pi.sub_apply,conditional,Taylor.reverse P h,polynomial, sq_abs,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable {L : Exhaustion} {w : ℕ → ℝ} {C : ℝ} {N : ℕ}

theorem pair (h : K.support (L.box N) ⊆ V) (hq : K.push q = q')
    (R : Sample J q') (H : (R.tower p' L).Control w C)
    (n : ℕ) (f : (↥V → A) → ℝ) :
    |signed R H (J.expand (L.box N) (conditional P h f)) -
      signed R H (J.expand (L.box N) (polynomial Q h p (n+1) f))| ≤
      (1+2*(N:ℝ)) * Real.sqrt (Taylor.remainder P Q h n 2 (fun _ => f)) := by
  rw [← map_sub,J.expand_sub]
  exact (bound R H _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (error P Q h hq n f)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
