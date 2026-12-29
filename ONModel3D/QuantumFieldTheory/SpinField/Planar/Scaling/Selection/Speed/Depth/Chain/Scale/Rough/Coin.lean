module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Rule
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Derivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-! The two sine bits of a constant supplementary law have uniform
first and second derivative bounds over the entire real input.
These bounds control variation of both the entrance and its velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Recovery.Letter Recovery.Layer.Match
open UniqueCFT.Report (Law)
open scoped Classical

theorem coin {A : Type} [Fintype A] (b : Law A) (e : Tag.Gain) (freq : ℝ) :
    let T := fun x : Fin 2 → ℝ => e.response b b freq x
    ∃ L ≥ (0:ℝ), (∀ x y, Draw.variation (T x) (T y) ≤ L*‖x-y‖) ∧
      (∀ x v, (∑ a, |fderiv ℝ (fun y => (T y).mass a) x v|) ≤ L*‖v‖) ∧
      ∀ x y v w, (∑ a, |fderiv ℝ (fun u => (T u).mass a) x v -
        fderiv ℝ (fun u => (T u).mass a) y w|) ≤ L*(‖v-w‖+‖x-y‖*‖w‖) := by
  intro T
  let s := if freq = 0 then (1:ℝ) else |freq|
  have hs : 0 < s := by
    by_cases h : freq = 0
    · simp [s,h]
    · simp [s,h,abs_pos.mpr h]
  have hT : Harmonic.Through (fun _ : Fin 2 => s) T := by
    intro x y hxy
    have hv (j : Fin 2) : Real.sin (freq*x j) = Real.sin (freq*y j) := by
      rcases lt_trichotomy freq 0 with h | h | h
      · simpa only [s,ite_eq_right h.ne,abs_of_neg h,neg_mul,Real.sin_neg,neg_inj] using hxy j
      · simp only [h,zero_mul]
      · simpa only [s,ite_eq_right h.ne',abs_of_pos h] using hxy j
    ext a
    simp only [T,Tag.Gain.response,Law.pair,Tag.Gain.law,Law.array,Tag.Gain.coin,hv]
  have ha (a : A × Tag.Bits) (x : Fin 2 → ℝ) : AnalyticAt ℝ (fun u => (T u).mass a) x :=
    e.response_analytic b (T := fun _ => b) (f := id)
      (fun _ => analyticAt_const) analyticAt_id freq a
  obtain ⟨B₁,hB₁,h₁⟩ := hT.bounds (fun _ => hs) ha 1
  obtain ⟨B₂,_,h₂⟩ := hT.bounds (fun _ => hs) ha 2
  let C := max B₁ B₂
  let D (a : A × Tag.Bits) := fderiv ℝ (fun u => (T u).mass a)
  have hC : 0 ≤ C := hB₁.le.trans (le_max_left _ _)
  have hD (a : A × Tag.Bits) (x : Fin 2 → ℝ) : ‖D a x‖ ≤ C := by
    have he := (h₁ a x).trans (le_max_left B₁ B₂)
    simpa only [norm_iteratedFDeriv_one] using he
  have hDD (a : A × Tag.Bits) (x : Fin 2 → ℝ) : ‖fderiv ℝ (D a) x‖ ≤ C := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 (D a) x‖ := (norm_iteratedFDeriv_one _).symm
      _ = ‖iteratedFDeriv ℝ 2 (fun u => (T u).mass a) x‖ := norm_iteratedFDeriv_fderiv
      _ ≤ _ := (h₂ a x).trans (le_max_right _ _)
  have hdiff (a : A × Tag.Bits) : Differentiable ℝ (D a) := by
    have hc : ContDiff ℝ 2 (fun u => (T u).mass a) :=
      (show AnalyticOnNhd ℝ (fun u => (T u).mass a) Set.univ from fun y _ => ha a y).contDiff
    exact (hc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgap (a : A × Tag.Bits) (x y : Fin 2 → ℝ) : ‖D a x-D a y‖ ≤ C*‖x-y‖ :=
    (convex_univ (𝕜 := ℝ) (E := Fin 2 → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hdiff a u) (fun u _ => hDD a u) (Set.mem_univ y) (Set.mem_univ x)
  have happly (a : A × Tag.Bits) (x v : Fin 2 → ℝ) : |D a x v| ≤ C*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((D a x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD a x) (norm_nonneg _))
  have hsum (F : A × Tag.Bits → ℝ) (M : ℝ) (hF : ∀ a, F a ≤ C*M) :
      (∑ a, F a) ≤ ((Fintype.card (A × Tag.Bits):ℝ)*C)*M :=
    (Finset.sum_le_sum fun a _ => hF a).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc])
  refine ⟨(Fintype.card (A × Tag.Bits):ℝ)*C,by positivity,?_,?_,?_⟩
  · intro x y
    apply hsum (fun a => |(T x).mass a - (T y).mass a|) ‖x-y‖
    intro a
    rw [← Real.norm_eq_abs]
    exact (convex_univ (𝕜 := ℝ) (E := Fin 2 → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (ha a u).differentiableAt) (fun u _ => hD a u) (Set.mem_univ y) (Set.mem_univ x)
  · intro x v
    exact hsum (fun a => |D a x v|) ‖v‖ (fun a => happly a x v)
  · intro x y v w
    apply hsum (fun a => |D a x v - D a y w|) (‖v-w‖+‖x-y‖*‖w‖)
    intro a
    have he : D a x v - D a y w = D a x (v-w) + (D a x - D a y) w := by
      rw [map_sub,sub_apply]
      ring
    have hgap' : |(D a x - D a y) w| ≤ C*(‖x-y‖*‖w‖) := by
      rw [← Real.norm_eq_abs,← mul_assoc]
      exact ((D a x-D a y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hgap a x y) (norm_nonneg _))
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (happly a x (v-w)) hgap').trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
end
