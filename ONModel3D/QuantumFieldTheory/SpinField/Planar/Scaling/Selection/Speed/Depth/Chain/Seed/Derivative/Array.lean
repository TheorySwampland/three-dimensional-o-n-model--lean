module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Variation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Array
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Ring

/-! The directional variation of a conditional word is bounded by
the sum of the variations spent at its sampling sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Recovery.Layer.Match Recovery.Letter Reference
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {T : Tag.Vector I → Law A} {C : ℝ}

theorem weight_variation_sum (h : Draw.Stable T C)
    (hT : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y)
    (V : Finset Site) (x v : ↥V → Tag.Vector I) :
    (∑ a, |fderiv ℝ (weight T V a) x v|) ≤ ∑ i : ↥V, C * ‖v i‖ := by
  let P (s : ℝ) : Law (↥V → A) := Law.array (fun i => T (x i + s • v i))
  have hb (s t : ℝ) : (∑ a, |(P s).mass a - (P t).mass a|) ≤
      (∑ i : ↥V, C*‖v i‖) * ‖t-s‖ := by
    calc
      _ ≤ ∑ i : ↥V, Draw.variation (T (x i+s • v i)) (T (x i+t • v i)) :=
        Change.array_le (fun i => T (x i+s • v i)) (fun i => T (x i+t • v i))
      _ ≤ ∑ i : ↥V, C * ‖(t-s) • v i‖ := Finset.sum_le_sum fun i _ => by
        have he : (x i+t • v i) - (x i+s • v i) = (t-s) • v i := by
          rw [sub_smul,add_sub_add_left_eq_sub]
        rw [← he]
        exact h.bound (x i+s • v i) (x i+t • v i)
      _ = _ := by
        simp only [norm_smul,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
  have hd (a : ↥V → A) : Differentiable ℝ (fun s => (P s).mass a) :=
    (show Differentiable ℝ (weight T V a) from fun y =>
      (analytic_weight T V a hT y).differentiableAt).comp
      ((differentiable_const x).add ((differentiable_id (𝕜 := ℝ) (E := ℝ)).smul_const v))
  have he (a : ↥V → A) :
      fderiv ℝ (fun s => (P s).mass a) 0 1 = fderiv ℝ (weight T V a) x v := by
    have ha : HasDerivAt (fun s => (P s).mass a) (fderiv ℝ (weight T V a) x v) 0 :=
      (analytic_weight T V a hT x).differentiableAt.hasFDerivAt.hasLineDerivAt v
    rw [ha.hasFDerivAt.fderiv]
    simp
  simpa only [he,norm_one,mul_one] using variation_bound hb hd 0 1

theorem weight_variation (h : Draw.Stable T C)
    (hT : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y)
    (V : Finset Site) (x v : ↥V → Tag.Vector I) :
    (∑ a, |fderiv ℝ (weight T V a) x v|) ≤ V.card * C * ‖v‖ := by
  refine (weight_variation_sum h hT V x v).trans ?_
  calc
    _ ≤ ∑ _ : ↥V, C * ‖v‖ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) h.nonneg
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
