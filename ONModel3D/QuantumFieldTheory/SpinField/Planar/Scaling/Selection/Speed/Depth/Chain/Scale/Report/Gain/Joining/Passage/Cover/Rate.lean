module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same enlarged constant at every disclosure, including
small windows where only normalization enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Filter Reference
open Carrier.Balance (tape)
open History (Stage)
open Real (exp exp_neg exp_pos exp_le_exp)
open UniqueCFT.Report (Law)
open Joining.Projection (costAt)
open scoped Classical

variable {d E : ℝ} {n L₀ : ℕ}

def price (L₀ : ℕ) (d E : ℝ) := 2 * max E (exp (d*L₀))

theorem price_pos (L₀ : ℕ) (d E : ℝ) : 0 < price L₀ d E :=
  mul_pos (by norm_num) ((exp_pos _).trans_le (le_max_right _ _))

theorem large (L₀ : ℕ) (d E : ℝ) (n : ℕ) :
    2 * costAt d E n ≤ costAt d (price L₀ d E) n := by
  unfold costAt price
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (by positivity)) (exp_pos _).le

theorem small (hd : 0 < d) (hn : n ≤ L₀) (E : ℝ) :
    2 ≤ costAt d (price L₀ d E) n := by
  have hl : exp (d*n) ≤ max E (exp (d*L₀)) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hd.le)).trans (le_max_right _ _)
  rw [costAt,price,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right ((price_pos L₀ d E).le)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))

variable {F C U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype U] [Nonempty U] {z : Letters (F × C)}
    {K : F → Law U} {b : U → C} {s : List (Stage (F × U))}

theorem Private.attained (h : Private K b) (hd : 0 < d) (hz : Trace.Strict z)
    (ht : History.first F U ∈ s) (p : ∀ V : Finset Site, Law (Trace.Pattern F V))
    (hv : ∀ V, Ports.Draws (tape (p V) K).mass (entries z V) (pair b))
    (hi : ∀ V, Inside s L₀ d E V (tape (p V) K).mass) :
    Shield.Attained z d (price L₀ d E) := by
  intro V i w n hw hn hV
  refine ⟨ℕ,atTop,fun _ => entries z V,inferInstance,fun _ => tendsto_const_nhds,
    .of_forall fun _ => ?_⟩
  intro S A Y Z _ f a g hx
  by_cases hl : L₀ ≤ n
  · exact (h.bound (hv V) (fun T => hi V _ ht T i w n hw hn hl hV)
      S f a g hx).trans (large _ _ _ _)
  exact (two (p := entries z V) (fun x _ => hz _ x) (Meet.Reading.total z V) f a g).trans
    (small hd (le_of_not_ge hl) E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
