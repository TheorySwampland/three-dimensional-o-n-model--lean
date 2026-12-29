module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Tested
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniformly bounded masses extend the testing relation to a continuous
weight. The limiting density need only be integrable on this support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

private theorem error {v h : X → ℝ} (hu : Integrable (fun x => f x * w x) μ)
    (hv : Integrable (fun x => f x * v x) μ) (hh : Integrable h μ) {δ : ℝ}
    (he : ∀ᵐ x ∂μ, |f x * (w x-v x)| ≤ |h x| * δ) :
    dist (∫ x, f x * w x ∂μ) (∫ x, f x * v x ∂μ) ≤ (∫ x, |h x| ∂μ) * δ := by
  rw [dist_eq_norm,← integral_sub hu hv,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hh.abs.mul_const _) ?_
  filter_upwards [he] with x hx
  rw [← mul_sub,Real.norm_eq_abs]
  exact hx

theorem uniform {S : Set X} (hS : Integrable (S.indicator f) μ)
    (hw : ∀ x, x ∉ S → w x = 0) (hf : Integrable (fun x => f x*w x) μ)
    (hi : ∃ M : ℝ, ∀ᶠ i in l, Integrable (F i) μ ∧
      (∫ x, |F i x| ∂μ) ≤ M ∧ Integrable (fun x => F i x*w x) μ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ v, Tested l μ F f v ∧ (∀ x, x ∉ S → v x = 0) ∧
      ∀ᵐ x ∂μ, |w x - v x| < ε) :
    Tested l μ F f w := by
  obtain ⟨M,hM⟩ := hi
  refine ⟨hf,hM.mono (fun _ h => h.2.2),Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let A := ∫ x, |(S.indicator f) x| ∂μ
  let B := |M| + |A| + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / (4 * B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨v,hv,hv',he⟩ := ha δ hd

  have hb : B*δ = ε/4 := by unfold δ; field_simp
  have hy := error hf hv.integrable hS (δ := δ) (by
    filter_upwards [he] with x hx
    by_cases hs : x ∈ S
    · rw [Set.indicator_of_mem hs,abs_mul]
      exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
    rw [hw x hs,hv' x hs,sub_self,mul_zero,abs_zero,Set.indicator_of_notMem hs,abs_zero,zero_mul])
  have hu : A ≤ B := by
    unfold B
    linarith only [le_abs_self A,abs_nonneg M]
  have hz := hy.trans ((mul_le_mul_of_nonneg_right hu hd.le).trans_eq hb)
  filter_upwards [hM,hv.eventual,Metric.tendsto_nhds.mp hv.limit _ (half_pos hε)]
    with i hi hi' hv''
  have hx := error hi.2.2 hi' hi.1 (δ := δ) (he.mono fun x he' => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he'.le (abs_nonneg _))
  have hm : M ≤ B := by
    unfold B
    linarith only [le_abs_self M,abs_nonneg A]
  have hl := hx.trans ((mul_le_mul_of_nonneg_right (hi.2.1.trans hm) hd.le).trans_eq hb)
  rw [dist_comm] at hz
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add_of_lt_of_le
    (add_lt_add_of_le_of_lt hl hv'') hz).trans_eq (by ring))

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
