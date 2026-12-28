module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Localize the response by cutting the source-to-cell matrix.
The cut is fixed independently of the test. The observation error
is controlled before integration against the tilted probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open MeasureTheory Finset Filter
open scoped Classical Topology

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {T : Tilt Ω}

/-- Decompose the response to a source into contributions from source
cells. Only the pairs in the prescribed support are retained. -/
structure Cut (T : Tilt Ω) where
  piece : Fin T.size → Fin T.size → Ω → Field 2
  continuous : ∀ i j, Continuous (piece i j)
  full : ∀ i x, T.response i x = ∑ j, piece i j x
  keep : Fin T.size → Fin T.size → Prop

namespace Cut

variable (P : Cut T)

def part (i j : Fin T.size) (x : Ω) : Field 2 :=
  if P.keep i j then P.piece i j x else 0

theorem continuous_part (i j : Fin T.size) : Continuous (P.part i j) := by
  unfold part
  by_cases h : P.keep i j
  · simpa only [h, ite_true] using P.continuous i j
  · simp only [h, ite_false]
    exact continuous_const

/-- Only the linear source is changed. -/
def trial : Tilt Ω :=
  { T with
    response := fun i x => ∑ j, P.part i j x
    continuous_response := fun i => continuous_finsetSum _ fun j _ => P.continuous_part i j }

theorem sample_eq [CompactSpace Ω] [OpensMeasurableSpace Ω] : P.trial.sample = T.sample := rfl

theorem response_bound {d : ℝ} (hd : 0 ≤ d) (f : SpinTest 2) (x : Ω)
    (he : ∀ i j, ¬ P.keep i j → |P.piece i j x f| ≤ d) (i : Fin T.size) :
    |P.trial.response i x f - T.response i x f| ≤ T.size * d := by
  change |(∑ j, P.part i j x) f - T.response i x f| ≤ _
  rw [P.full, sum_apply, sum_apply, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (j : Fin T.size) : |P.part i j x f - P.piece i j x f| ≤ d := by
    by_cases h : P.keep i j
    · simpa [part, h] using hd
    · simpa [part, h] using he i j h
  simpa using (sum_le_sum (s := univ) fun j _ => hh j)

theorem error {d : ℝ} (hd : 0 ≤ d) (f : SpinTest 2) (x : Ω)
    (hw : ∀ i, 1/2 ≤ T.weight i x)
    (he : ∀ i j, ¬ P.keep i j → |P.piece i j x f| ≤ d) :
    |P.trial.observable x f - T.observable x f| ≤ 2 * (T.size : ℝ) ^ 2 * d := by
  rw [Tilt.observable_apply, Tilt.observable_apply]
  change |(∑ i : Fin T.size, (T.weight i x)⁻¹ * P.trial.response i x f) -
    ∑ i, (T.weight i x)⁻¹ * T.response i x f| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin T.size) :
      |(T.weight i x)⁻¹ * P.trial.response i x f - (T.weight i x)⁻¹ * T.response i x f| ≤
        2 * (T.size * d) := by
    rw [← mul_sub, abs_mul, abs_inv, abs_of_pos (T.positive i x)]
    exact mul_le_mul (by simpa using
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (hw i))
      (P.response_bound hd f x he i) (abs_nonneg _) (by norm_num)
  refine (sum_le_sum (s := univ) fun i _ => hh i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The reflected pairs and the original probability factor are
unchanged when the source response is cut. -/
def split (R : Split T) : Split P.trial :=
  ⟨R.flip, R.agree, R.side, R.pair, R.image, R.weight, R.local_weight, R.base⟩

end Cut

theorem close_of_cut {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, CompactSpace (Ω n)]
    [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}
    (P : ∀ n, Cut (T n)) {p : Seminorm ℝ (SpinTest 2)} {d : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, 0 ≤ d n) (hw : ∀ᶠ n in atTop, ∀ i x, 1/2 ≤ (T n).weight i x)
    (he : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ x i j, ¬ (P n).keep i j →
      |(P n).piece i j x f| ≤ d n)
    (ht : Tendsto (fun n => ((T n).size : ℝ) ^ 2 * d n) atTop (𝓝 0)) :
    Close T (fun n => (P n).trial) p (fun n => 2 * ((T n).size : ℝ) ^ 2 * d n) := by
  refine ⟨by simpa only [mul_assoc, mul_zero] using ht.const_mul 2, ?_⟩
  filter_upwards [hd, hw, he] with n hd' hw' he'
  exact ⟨(P n).sample_eq, fun f hf x => (P n).error hd' f x (fun i => hw' i x) (he' f hf x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
