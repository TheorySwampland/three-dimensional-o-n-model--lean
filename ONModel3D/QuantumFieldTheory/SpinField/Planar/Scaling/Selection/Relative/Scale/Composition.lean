module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Tensor
public import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed analytic map, such as the inverse marker coordinate,
may be applied on every scale with the same geometric constants.
Only positive degrees of the inner series enter the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open scoped ENNReal NNReal

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : FormalMultilinearSeries ℝ X Y} {q : FormalMultilinearSeries ℝ Y Z}
    {f : X → Y} {g : Y → Z} {o : X} {z : Y} {L C A B ρ : ℝ}

theorem series (h : AnalyticAt ℝ g z) :
    ∃ q : FormalMultilinearSeries ℝ Y Z, ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
      HasFPowerSeriesAt g q z ∧ ∀ n, ‖q n‖ ≤ B * A^n := by
  obtain ⟨q,r,hq⟩ := h
  obtain ⟨a,ha,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  have ha' : 0 < a := ENNReal.coe_pos.mp ha
  obtain ⟨D,hD,hd⟩ := q.norm_le_div_pow_of_pos_of_lt_radius ha' (hr.trans_le hq.r_le)
  refine ⟨q,max 1 (a:ℝ)⁻¹,D,le_max_left _ _,hD,hq.hasFPowerSeriesAt,fun n => ?_⟩
  refine (hd n).trans ?_
  rw [div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) hD.le

theorem composed (hL : 0 ≤ L) (hC : 1 ≤ C) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ n > 0, ‖p n‖ ≤ C * L^n) (hq : ∀ n, ‖q n‖ ≤ B * A^n)
    (n : ℕ) : ‖q.comp p n‖ ≤ B * (2 * (A*C*L))^n := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have ha : 0 ≤ A := zero_le_one.trans hA
  have ht (u : Composition n) : ‖q.compAlongComposition p u‖ ≤ B * (A*C*L)^n := by
    have hv : (∏ i, ‖p (u.blocksFun i)‖) ≤ C^n * L^n := by
      calc
        _ ≤ ∏ i, C * L^(u.blocksFun i) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hp _ (u.one_le_blocksFun i)
        _ = C^u.length * L^n := by
          rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum,u.sum_blocksFun]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC u.length_le) (by positivity)
    refine (q.compAlongComposition_norm p u).trans ?_
    calc
      _ ≤ B * A^n * (C^n * L^n) := mul_le_mul
        ((hq _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA u.length_le) hB))
        hv (by positivity) (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  calc
    _ ≤ ∑ _ : Composition n, B * (A*C*L)^n :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ht c)
    _ = 2^(n-1) * (B * (A*C*L)^n) := by
      rw [Finset.sum_const,Finset.card_univ,composition_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 2^n * (B * (A*C*L)^n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le n _)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem uniform [CompleteSpace Z] (hρ : 0 < ρ) (hC : 1 ≤ C) (h : AnalyticAt ℝ g z) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : X → Y) (o : X), f o = z → Chart.Majorant f o ρ C → Geometric (g ∘ f) o A B := by
  obtain ⟨q,A,B,hA,hB,hq,hb⟩ := series h
  let L := max 1 (2*ρ)⁻¹
  have hL : 1 ≤ L := le_max_left _ _
  have h₁ : 0 < C := zero_lt_one.trans_le hC
  have h₂ : 0 < A := zero_lt_one.trans_le hA
  have h₃ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨2*(A*C*L),B,by positivity,hB,?_⟩
  intro X _ _ f o ho hf
  obtain ⟨p,hp,hp'⟩ := hf
  have he : HasFPowerSeriesAt g q (f o) := ho.symm ▸ hq
  exact of_series (he.comp hp.hasFPowerSeriesAt) (composed h₃.le hC hA hB.le
    (positive_degree hρ hL (le_max_right _ _) h₁.le hp') hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
