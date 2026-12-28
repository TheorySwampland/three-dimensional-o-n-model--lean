module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Transfer
import Mathlib.Tactic.Abel

/-! The two corrected laws in one genuine reverse step. The test
may vary on the entire fine window with an arbitrary sign on each
word. There is no loss proportional to the size of the alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping Green Trajectory Asymptotics Filter
open scoped Classical

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {N R : ι → ℕ}
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {p q : ι → ℤ → Letters A} {b : ℕ} {K : Channel b A}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Reading.Tests A E} {D : Reading.Tests A F}
    {w : ℕ → ℕ → ℝ} {C : ℝ}


theorem update (P : ∀ s i, Sample B (p s i)) (Q : ∀ s i, Sample D (q s i))
    (H : ∀ s i, (reports cubes Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports cubes Q p) w)
    (i : Position l a)
    (hp : ∀ᶠ s in l, K.push (p s (i.val s-1)) = p s (i.val s) ∧
      K.push (q s (i.val s-1)) = q s (i.val s))
    (hq : ∀ᶠ s in l, K.push (p s (i.val s)) = p s (i.val s+1) ∧
      K.push (q s (i.val s)) = q s (i.val s+1))
    (h : ∀ s, K.support (cubes.box (N s)) ⊆ cubes.box (R s+1))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {M : ℕ} (hR : (fun s => (R s:ℝ)) =O[l] fun s => window a s ^ M)
    (hN : Slow l a (fun s => (N s:ℝ)))
    {X : ∀ s, (↥(cubes.box (R s+1)) → A) → ℝ} (hX : ∀ᶠ s in l, ∀ x, |X s x| ≤ 1)
    (m : ℕ) :
    ∀ᶠ n in atTop, (fun s =>
      corrected (laws Q) H s (i.val s) (D.expand (cubes.box (R s+1)) (X s)) -
      corrected (laws Q) H s (i.val s+1) (D.expand (cubes.box (N s))
        (polynomial (Q s (i.val s)) (h s) (p s (i.val s)) (n+1) (X s)))) =O[l]
      fun s => a s ^ m := by
  have hR' : Slow l a (fun s => ((R s+1:ℕ):ℝ)) := by
    simp only [Nat.cast_add,Nat.cast_one]
    exact Taylor.slow_add (Taylor.slow_of_poly ha hR) (Taylor.slow_const ha 1)
  have hf := moving Q H ha hr i (R := fun s => R s+1) hR' hw hX m
  let Y s := conditional (P s (i.val s)) (h s) (X s)
  have hY : ∀ᶠ s in l, ∀ y, |Y s y| ≤ 1 :=
    hX.mono fun s hs => bounded (P s (i.val s)) (h s) hs
  have hc := moving Q H ha hr (i.next ha) hN hw hY m
  have hd := transfer P Q H ha hr i hp (hq.mono fun _ hs => hs.2) h hw hR hN hX m
  filter_upwards [hd] with n hn
  refine ((hf.sub hc).add hn).congr' ?_ EventuallyEq.rfl
  filter_upwards [hq] with s hs
  change _ - (_ - ∑ y, entries (p s (i.val s+1)) (cubes.box (N s)) y *
    conditional (P s (i.val s)) (h s) (X s) y) + _ = _
  rw [expectation _ _ hs.1]
  change _ - (corrected (laws Q) H s (i.val s+1)
    (D.expand (cubes.box (N s)) (conditional (P s (i.val s)) (h s) (X s))) - _) + _ = _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
