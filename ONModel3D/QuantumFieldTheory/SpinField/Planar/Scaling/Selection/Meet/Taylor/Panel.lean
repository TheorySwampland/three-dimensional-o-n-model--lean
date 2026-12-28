module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint Taylor control of one full fine window. The posterior is
evaluated on the genuine fine test and the logarithm uses the actual
two coarse probabilities. The order, the input table and the moment
paying for both remainders are shared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open Reference Reading Finset UniqueCFT.Report
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b : ℕ} {K : Channel b A} {S V : Finset Site} {κ : ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Reading.Tests A E} {D : Reading.Tests A F}
    (P : Sample B p) (Q : Sample D q) (h : K.support S ⊆ V)

/-- The direction is the log likelihood on the fine table. -/
def direction (p q : Letters A) (V : Finset Site) (x : ↥V → A) :=
  Real.log (entries p V x / entries q V x)

def coarse (p : Letters A) (y : ↥S → A) :=
  logarithm ((table q Q.positive V).posterior (kernel h) y) (direction p q V)

def fine (p : Letters A) (y : ↥S → A) (X : (↥V → A) → ℝ) :=
  response ((table q Q.positive V).posterior (kernel h) y) (direction p q V) X

def remainder (n d : ℕ) (X : (↥S → A) → (↥V → A) → ℝ) :=
  ∑ y, entries (K.push q) S y *
    (|direction (K.push p) (K.push q) S y - WordJet.read (n+1) (coarse Q h p y)|^d +
      |Reverse.average K p S P y (B.expand V (X y)) - WordJet.read (n+1) (fine Q h p y (X y))|^d)

def costBoth (n d : ℕ) := logCost n ^ d + ratioCost (n+1) ^ d

theorem cost_nonneg (n d : ℕ) : 0 ≤ costBoth n d := by
  unfold costBoth logCost ratioCost
  positivity

theorem nonneg (n d : ℕ) (X : (↥S → A) → (↥V → A) → ℝ) :
    0 ≤ remainder P Q h n d X := by
  unfold remainder
  exact sum_nonneg fun _ _ => mul_nonneg MeasureTheory.measureReal_nonneg (by positivity)

theorem panel (n : ℕ) {d : ℕ} (hd : 0 < d) {X : (↥S → A) → (↥V → A) → ℝ}
    (hX : ∀ y x, |X y x| ≤ 1) :
    remainder P Q h n d X ≤
      costBoth n d * moment (table q Q.positive V) (direction p q V) ((n+2)*d) := by
  let a := table p P.positive V
  let c := table q Q.positive V
  have ha := forward a c (kernel h) n hd
  have hc := backward a c (kernel h) (n+1) hd hX
  simp only [a,c,push_mean,logChange,push,reverse P h] at ha hc
  rw [remainder]
  simp only [mul_add,sum_add_distrib]
  rw [costBoth,add_mul]
  exact add_le_add ha hc

/-- For arbitrary alphabet size and arbitrary support, only the
original comparison moment and the single-site floor remain. -/
theorem bound (hκ : 0 < κ) (hp : Lower p κ) (hq : Lower q κ) (n : ℕ)
    {d : ℕ} (hd : 0 < d) {X : (↥S → A) → (↥V → A) → ℝ}
    (hX : ∀ y x, |X y x| ≤ 1) :
    remainder P Q h n d X ≤
      costBoth n d * (2 * loss κ V ^ ((n+2)*d) * (record p q V).moment ((n+2)*d)) :=
  (panel P Q h n hd hX).trans
    (mul_le_mul_of_nonneg_left (mixture hκ hp hq V _) (cost_nonneg n d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
