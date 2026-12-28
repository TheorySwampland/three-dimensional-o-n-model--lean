module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Moving
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! A moving coarse test is paired against the single corrected
law. The degree needed to pay for its L² error is independent of
the values of the fine test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping Green Trajectory Asymptotics Filter
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {N R : ι → ℕ}

theorem charge (ha : PositiveScale l a) (hN : Slow l a (fun s => (N s:ℝ)))
    {m : ℕ} {f g : ι → ℝ} (hg : g =O[l] fun s => a s ^ ((m+1)*2))
    (h : ∀ᶠ s in l, |f s| ≤ (1+2*(N s:ℝ)) * Real.sqrt (g s)) :
    f =O[l] fun s => a s ^ m := by
  have hw := Taylor.slow_add (Taylor.slow_const ha 1) ((Taylor.slow_const ha 2).mul hN)
  have ht : (fun s => Real.sqrt (g s)) =O[l] fun s => a s ^ (m+1) := by
    refine (hg.sqrt (ha.pos.mono fun _ hs => pow_nonneg hs.le _)).congr' EventuallyEq.rfl ?_
    filter_upwards [ha.pos] with s hs
    rw [pow_mul,Real.sqrt_sq (by positivity)]
  have hb : (fun s => Real.sqrt (g s)) =O[l] rate a (m+1) :=
    ht.trans (((scale_rate ha).pow (m+1)).congr_right fun s => by
      rw [rate_pow,Nat.cast_add,Nat.cast_one,one_mul])
  have he := ((hw 1 one_pos).mul hb).congr_right (rate_mul a (-1) (m+1))
  rw [show -1+((m:ℝ)+1) = m by ring] at he
  refine IsBigO.trans ?_ (he.trans (ha.exponent m (Eventually.of_forall fun _ => le_rfl)))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h] with s hs
  exact (Real.norm_eq_abs _).le.trans hs

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {p q : ι → ℤ → Letters A} {b : ℕ} {K : Channel b A}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Reading.Tests A E} {D : Reading.Tests A F}
    {w : ℕ → ℕ → ℝ} {C : ℝ}

theorem transfer (P : ∀ s i, Sample B (p s i)) (Q : ∀ s i, Sample D (q s i))
    (H : ∀ s i, (reports cubes Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports cubes Q p) w)
    (i : Position l a)
    (hp : ∀ᶠ s in l, K.push (p s (i.val s-1)) = p s (i.val s) ∧
      K.push (q s (i.val s-1)) = q s (i.val s))
    (hq : ∀ᶠ s in l, K.push (q s (i.val s)) = q s (i.val s+1))
    (h : ∀ s, K.support (cubes.box (N s)) ⊆ cubes.box (R s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {M : ℕ} (hR : (fun s => (R s:ℝ)) =O[l] fun s => window a s ^ M)
    (hN : Slow l a (fun s => (N s:ℝ)))
    {X : ∀ s, (↥(cubes.box (R s+1)) → A) → ℝ} (hX : ∀ᶠ s in l, ∀ x, |X s x| ≤ 1)
    (m : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      corrected (laws Q) H s (i.val s+1) (D.expand (cubes.box (N s))
        (conditional (P s (i.val s)) (h s) (X s))) -
      corrected (laws Q) H s (i.val s+1) (D.expand (cubes.box (N s))
        (polynomial (Q s (i.val s)) (h s) (p s (i.val s)) (n+1) (X s)))) =O[l]
      fun s => a s ^ m := by
  have hb := Taylor.actual_window P Q ha hr i hp h hw hR (X := fun s _ => X s)
    (hX.mono fun _ hs _ => hs) (by decide : 0 < 2) ((m+1)*2)
  filter_upwards [hb] with n hn
  apply charge ha hN hn
  filter_upwards [hq] with s hs
  exact pair (P s (i.val s)) (Q s (i.val s)) (h s) hs
    (Q s (i.val s+1)) (H s (i.val s+1)) n (X s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
