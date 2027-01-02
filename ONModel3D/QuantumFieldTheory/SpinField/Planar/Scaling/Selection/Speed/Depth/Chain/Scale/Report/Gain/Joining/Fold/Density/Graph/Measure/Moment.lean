module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay a moment estimate once for the full product by summing over the common finite sampling set. No extra factor is charged for each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Reconcile.Rebase (price)
open Real (exp)
variable {x : X} {r : ℕ} {B H ε : ℝ}

theorem moment {I : Type} {S : Finset I} {p : I → ℝ} {f : I → X → Direction}
    (R : FormalMultilinearSeries ℝ X X) (hr : 1 ≤ r) (hp : ∀ o ∈ S, 0 ≤ p o)
    (hH : 0 ≤ H) (hx : ‖x‖ ≤ 1)
    (hf : ∀ y, ‖y‖ ≤ 1 → ∑ o ∈ S, p o * testNorm k 1 (f o y)^r ≤ H^r) :
    ∑ o ∈ S, p o * testNorm k 1 (replace R (f o) x)^r ≤
      ((directions X k).card * (price R k * H))^r := by
  let D := directions X k
  let a := price R k
  have ha : 0 ≤ a := Reconcile.Rebase.positive _ _
  have hd : (1:ℝ) ≤ D.card := Nat.one_le_cast.mpr
    (Finset.card_pos.mpr (directions_nonempty X k))
  calc
    _ ≤ ∑ o ∈ S, ∑ y ∈ D, a^r * (p o * testNorm k 1 (f o y)^r) := by
      refine sum_le_sum fun o ho => ?_
      obtain ⟨y,hy,he⟩ := sampled R (f o) k hx
      refine le_trans ?_ (single_le_sum (f := fun z => a^r * (p o * testNorm k 1 (f o z)^r))
        (fun z _ => mul_nonneg (pow_nonneg ha _)
          (mul_nonneg (hp _ ho) (pow_nonneg (apply_nonneg ..) _))) hy)
      rw [mul_left_comm,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..) he _) (hp o ho)
    _ ≤ ∑ _y ∈ D, a^r * H^r := by
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf y (small hy)) (pow_nonneg ha _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by omega))
        (mul_nonneg (pow_nonneg ha _) (pow_nonneg hH _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
