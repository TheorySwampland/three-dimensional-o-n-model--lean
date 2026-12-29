module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Improve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Weight
import Mathlib.Tactic.Linarith

/-! A price-sized window around a moving center follows the same actual update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Filter Reference
open Residue.Sheet (Point)
open Meet (PositiveScale window)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {L : ℝ}

def shifted (f : ℕ → ℤ → Letters A) (s : Test w L) (j : ℤ) (i : ℕ) :=
  f s.1.1 (s.1.2.val + j + i)

private theorem abs_add_step (j : ℤ) (i : ℕ) :
    ((j + (i : ℤ)).natAbs : ℝ) ≤ (j.natAbs : ℝ) + (i : ℝ) := by
  have h : ((j + (i : ℤ)).natAbs : ℝ) ≤ (↑(j.natAbs + (i : ℤ).natAbs) : ℝ) :=
    Nat.cast_le.mpr (Int.natAbs_add_le j (i : ℤ))
  simpa only [Nat.cast_add, Int.natAbs_natCast] using h

omit [MeasurableSingletonClass A] in
theorem sample_window (hw : PositiveScale l w) {m : ℕ} (hm : 0 < m)
    (D : Detector A X) (p q : ℕ → ℤ → Letters A) (L : ℝ) :
    ∀ᶠ s in sample l w m L, 1 - Real.log (price D p q s) ≤ (4 * (m : ℝ)) * window w s.1.1 := by
  have ht : Tendsto (fun s : Test w L => s.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  have hfloor : ∀ᶠ s in sample l w m L, w s.1.1 ^ (2 * m) ≤ s.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  filter_upwards [(radius hw m L).pos, ht.eventually hw.pos, hfloor] with s hH hw₀ hf
  have hlog := Real.log_le_log (pow_pos hw₀ _) hf
  calc
    _ ≤ 2 * (1 - Real.log s.2) := Gain.time hH (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ 2 * (1 - Real.log (w s.1.1 ^ (2 * m))) := by linarith only [hlog]
    _ ≤ _ := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, window]
      nlinarith only [hm']

theorem push {b : ℕ} {K : Channel b A} {u : Letters A} {v : ℕ → ℤ → Letters A} {κ : ℝ}
    (hv : Track l w K u v κ) (hw : PositiveScale l w) {m : ℕ} (hm : 0 < m)
    (D : Detector A X) (p q : ℕ → ℤ → Letters A) (L : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ s in sample l w m L, ∀ j : ℤ, (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
      ∀ i : ℕ, (i : ℝ) ≤ C * (1 - Real.log (price D p q s)) →
        K.push (shifted v s j i) = shifted v s j (i + 1) := by
  let B := L + 8 * C * (m : ℝ)
  have ht : Tendsto (fun s : Test w L => s.1.1) (sample l w m L) l :=
    tendsto_comap.comp (first l w m L)
  filter_upwards [ht.eventually (eventually_comap.mp (hv.push B)), sample_window hw hm D p q L]
    with s hs hw' j hj i hi
  have habs : ((j + (i : ℤ)).natAbs : ℝ) ≤ (2 * C) * (1 - Real.log (price D p q s)) :=
    (abs_add_step j i).trans (by linarith only [hj, hi])
  have hposition : ((s.1.2.val + (j + (i : ℤ))).natAbs : ℝ) ≤ B * window w s.1.1 := calc
    _ ≤ (s.1.2.val.natAbs : ℝ) + ((j + (i : ℤ)).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_add_le s.1.2.val (j + (i : ℤ))
    _ ≤ L * window w s.1.1 + (2 * C) * (1 - Real.log (price D p q s)) :=
      add_le_add s.1.2.property habs
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hw' (mul_nonneg zero_le_two hC.le)
      dsimp [B]
      linarith only [h]
  let z : Point (fun n => B * window w n) := ⟨s.1.1, s.1.2.val + (j + (i : ℤ)), hposition⟩
  have hz := hs z rfl
  change K.push (v s.1.1 (s.1.2.val + (j + (i : ℤ)))) =
    v s.1.1 ((s.1.2.val + (j + (i : ℤ))) + 1) at hz
  simpa only [shifted, Nat.cast_add, Nat.cast_one, add_assoc] using hz

omit [MeasurableSingletonClass A] in
theorem small {D : Detector A X} {p q : ℕ → ℤ → Letters A} {k a : ℕ} {σ C : ℝ}
    {s : Test w L} {j : ℤ} {i : ℕ} (hc : controls D p q k a σ (2 * C) s)
    (hj : (j.natAbs : ℝ) ≤ C * (1 - Real.log (price D p q s)))
    (hi : (i : ℝ) ≤ C * (1 - Real.log (price D p q s))) :
    distance k a (shifted p s j i) (shifted q s j i) ≤ price D p q s ^ σ := by
  have h := hc (j + (i : ℤ)) ((abs_add_step j i).trans (by linarith only [hj, hi]))
  simpa only [strong, shifted, add_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
end
