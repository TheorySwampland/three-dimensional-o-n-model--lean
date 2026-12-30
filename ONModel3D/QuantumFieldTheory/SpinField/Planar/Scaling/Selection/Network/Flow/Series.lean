module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fee
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A sum over concentric chains at a steady table. The analytic weight
bound gives absolute convergence before the template words are combined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory

theorem count_series {f : ℕ → ℝ} {x : ℝ} (h : HasSum f x) :
    ∫ n, f n ∂Measure.count = x := by
  rw [integral_countable (integrable_count_iff.mpr h.summable.norm)]
  refine (tsum_congr fun n => ?_).trans h.tsum_eq
  rw [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {V : Family → ℝ}
    {P : Type*} [MeasurableSpace P]

theorem half_series (S : Symbol C hb o (P × ℕ)) {c : Weight P}
    (hc : S.weight = c.pull Prod.fst measurable_fst) (hV : Steady C hb o V) (p : P) :
    HasSum (fun n : ℕ => (1/2)^n * S.form V (p,n))
      (∫ n : ℕ, (1/2)^n * S.form V (p,n) ∂Measure.count) := by
  let u : Wide := ⟨0,le_rfl,zero_le_one⟩
  have he (n) : S.form V (p,n) = S.map o (u,(p,n)) * c.level u p := by
    have h := S.eval.self_of_nhds u (p,n)
    rw [hV u,hc] at h
    exact h.symm
  have hs : Summable fun n : ℕ => (1/2)^n * S.form V (p,n) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (‖S.map o‖ * ‖c.level u p‖)) fun n => ?_
    rw [he,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Table.norm_eval_le _ _) (norm_nonneg _)) (by positivity)
  rw [count_series hs.hasSum]
  exact hs.hasSum

end Symbol

namespace Frame

variable {κ : Type} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {P : Type*} [MeasurableSpace P]

theorem tally_sum (hV : Steady F.cost F.period_pos o V) (σ : P × ℕ → Family)
    (hσ : Measurable σ) (c : Weight P) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (p : P) (hc : 0 ≤ c.size p) (h : ∀ n, |F.puff n| * F.fee (σ (p,n)) ≤ F.bound * c.amp p)
    (β : ℝ) (he : ∀ n, G.form V n = (F.ratio.val^n)⁻¹ * β^n) :
    HasSum (fun n : ℕ => β^n * V (σ (p,n))) ((F.tally (F.read o σ hσ) c G hG).form V p) := by
  let Y := c.pull (Prod.fst : P × ℕ → P) measurable_fst
  let S := F.scale (F.read o σ hσ) Y (fun p => F.puff p.2) F.measurable_puff
  let T := S.weigh (G.pull Prod.snd measurable_snd) (Symbol.pull_one hG _ _)
  have ht (n : ℕ) : Weight.trim (F.diagram.pull σ hσ) Y (fun p => F.puff p.2) F.bound (p,n) =
      F.puff n :=
    Weight.trim_diagram F.ratio.property F.cost_pos hσ (c := Y) (u := fun p => F.puff p.2)
      (p := (p,n)) hc (h n)
  refine (T.half_series (c := c) rfl hV p).congr_fun fun n => ?_
  symm
  change (1/2:ℝ)^n * (Weight.trim (F.diagram.pull σ hσ) Y (fun p => F.puff p.2) F.bound (p,n) *
    V (σ (p,n)) * G.form V n) = _
  have h₁ : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow,div_mul_cancel₀ _ two_ne_zero,one_pow]
  have h₂ := mul_inv_cancel₀ (pow_ne_zero n F.ratio.property.ne')
  rw [ht,he,puff]
  calc
    _ = ((1/2:ℝ)^n * 2^n) * (F.ratio.val^n * (F.ratio.val^n)⁻¹) * (β^n * V (σ (p,n))) := by ring
    _ = _ := by rw [h₁,h₂,one_mul,one_mul]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
