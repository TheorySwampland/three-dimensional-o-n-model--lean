module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed positive channel from the twenty-seven letters of
the children to one parent letter. It depends on the grid and the
dimension, and works for arbitrary values of the signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade

open MeasureTheory
open Recovery.Letter
open Piece (Row Heights Vector table rule continuous_table)
open Quantize (Plan)
open UniqueCFT.Report (Law)

variable {q r : ℕ} {Δ m δ : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (P : Plan H (volume : Measure (Heights q)))
    (u : Order q r) (hΔ : Δ < 3/4) (e : Tag.Gain)

abbrev Alphabet (r : ℕ) := P.Alphabet (Row q r × Fin 2)

def parent : (Branch → Alphabet P r) → Law (Alphabet P r) :=
  (reduce u hΔ).kernel (P.partition _) (Draw.power
    (fun _ : Branch => (P.partition (Row q r × Fin 2)).decoder)
    (Equiv.refl _) (Equiv.refl _)) e

def expense (m : ℝ) (x : Vector q r) := (P.partition _).loss (table q r m x)

set_option synthInstance.maxSize 512 in
theorem parent_error (hm : 0 < m) (x : Branch → Vector q r)
    (p : Branch → Law (Alphabet P r)) :
    ∑ b, |((Law.array p).bind (parent P u hΔ e)).mass b -
      (rule P r m (join u Δ x)).mass b| ≤
      2 * e.val + ∑ d, (expense P m (x d) + ∑ a, |(p d).mass a - (rule P r m (x d)).mass a|) := by
  let T := P.partition (Row q r × Fin 2)
  have hx (v : Vector q r) : Measurable (table q r m v) :=
    (continuous_table q r m).measurable.comp measurable_prodMk_left
  have h₁ := (reduce u hΔ).error T (Draw.power (fun _ : Branch => T.decoder)
    (Equiv.refl _) (Equiv.refl _)) e (Law.array p)
    (Plan.measurable_rows fun d => hx (x d)) (hx _) (reduce_sends u hm hΔ x)
  have h₂ := Draw.power_loss (fun _ : Branch => T.decoder) (Equiv.refl _)
    (Equiv.refl _) p (fun d => hx (x d))
  refine h₁.trans (add_le_add le_rfl (h₂.trans (Finset.sum_le_sum fun d _ => ?_)))
  exact Draw.loss_change T.decoder (p d) (rule P r m (x d)) (hx (x d))

def Accurate (r : ℕ) (m δ : ℝ) := ∀ x : Vector q r, expense P m x ≤ δ * (1+‖x‖)

open Metric

theorem accurate (q r : ℕ) (m : ℝ) (hδ : 0 < δ) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {P : Plan H (volume : Measure (Heights q))}, P.Accurate R d → Accurate P r m δ := by
  let B := ↥(closedBall (0 : Vector q r) (2/δ))
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : B → Heights q → Vector q r := fun x => table q r m x.val
  have hg : Continuous (Function.uncurry G) :=
    (continuous_table q r m).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R,d,hR,hd,h⟩ := Quantize.uniform hg hδ
  refine ⟨R,d,hR,hd,?_⟩
  intro H _ _ _ P hp x
  by_cases hx : ‖x‖ ≤ 2/δ
  · exact (h (P.partition _) hp.close ⟨x,mem_closedBall.mpr (by rwa [dist_zero_right])⟩).trans
      (le_mul_of_one_le_right hδ.le (le_add_of_nonneg_right (norm_nonneg _)))
  have hm : Measurable (table q r m x) :=
    (continuous_table q r m).measurable.comp measurable_prodMk_left
  refine ((P.partition _).loss_max hm).trans ?_
  have hh := (div_le_iff₀ hδ).mp (le_of_not_ge hx)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Degrade
end
