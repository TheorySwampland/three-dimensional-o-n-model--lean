module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The exceptional part of the terminal signed average is already
within the one-step error allowance of the full reverse calculation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Reference Meet.Reading Meet.Taylor
open Meet.Clipping (direct)
open Recovery.Layer.Band
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d : ℝ} {s a J N₀ : ℕ}

private theorem exceptional (κ : ℝ) (a J N₀ s : ℕ) (hd : 0 < d) :
    2 * (2 * d^(-(N₀:ℝ))) * (2 * ((1+(s:ℝ))^a * d))^(2*J) ≤
      Variation.cost κ J a N₀ s d := by
  have hl : 2 ≤ loss κ (box s) := le_add_of_nonneg_right (by positivity)
  have hc : 2 * (2 * d^(-(N₀:ℝ))) ≤ 12 * d^(-(N₀:ℝ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hd.le _)
  unfold Variation.cost
  dsimp only
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact mul_le_mul hc (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hl (by positivity)) _) (by positivity) (by positivity)

theorem signed (hκ : 0 < κ) (hC : 0 < d)
    (hp : Lower p κ) (hq : Lower q κ) (hJ : 0 < J)
    (ha : distance (2*J) a p q ≤ d) (f : Word A s → ℝ)
    (hb : ∀ x, |f x| ≤ 2 * d ^ (-(N₀:ℝ))) :
    |direct (record p q (box s)) f| ≤
      4 * ‖(Hilbert.tests q).expand (box s) f‖ + Variation.cost κ J a N₀ s d :=
  (direct_le hκ hp hq (by omega) ha s f hb (by positivity)).trans
    (add_le_add le_rfl (exceptional κ a J N₀ s hC))

theorem center (hq : ∀ S x, 0 < entries q S x) (f : Word A s → ℝ)
    {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    let f₀ := fun x => f x - Meet.Mixing.mean q (box s) f
    Meet.Mixing.mean q (box s) f₀ = 0 ∧ ∀ x, |f₀ x| ≤ 2*M := by
  let Q := table q hq (box s)
  intro f₀
  constructor
  · change Q.mean (fun x => f x - Q.mean f) = 0
    rw [UniqueCFT.Report.Law.mean_sub,UniqueCFT.Report.Law.mean_const,sub_self]
  · intro x
    exact (abs_sub (f x) (Q.mean f)).trans ((add_le_add (hf x) (Q.abs_mean_bound hf)).trans_eq
      (two_mul _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
