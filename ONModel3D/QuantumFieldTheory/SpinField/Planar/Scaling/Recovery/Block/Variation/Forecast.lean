module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Letter

/-! Sum the prediction error for the individual letters under the
second marginal, without a lower bound on their masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω × Ω → ℝ}
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {u : Ω → I} {η : ℝ} {n : ℕ}

theorem forecast (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable u) (hp : Predict μ mA mB u η)
    {f : Ω → Fin n} (hf : Measurable[mB] f) {g : Fin n → Ω → ℝ}
    (hg : ∀ j, Integrable (g j) μ) :
    (∫ q, |g (f q.2) q.1 -
      average μ u (flag (cell f (f q.2))) q.1 / μ.real (cell f (f q.2))| ∂μ.prod μ) ≤
    (∫ q, |K q - g (f q.2) q.1| ∂μ.prod μ) + n * η := by
  let a (j : Fin n) := average μ u (flag (cell f j))
  let V (j : Fin n) (x : Ω) := |(μ[flag (cell f j) | mA]) x - a j x|
  have hi (j : Fin n) : Integrable (a j) μ := integrable_average μ hu _
  have hv (j : Fin n) : Integrable (V j) μ := (integrable_condExp.sub (hi j)).abs
  have hd (j : Fin n) : MeasurableSet[mB] (cell f j) := measurable_cell (m := mB) hf j
  have hm : Measurable f := hf.mono hb le_rfl
  have ht : Integrable (fun q => |K q - g (f q.2) q.1|) (μ.prod μ) :=
    (h.integrable.sub (integrable_code hm hg)).abs
  have hs : Integrable (fun q => |g (f q.2) q.1 - a (f q.2) q.1 / μ.real (cell f (f q.2))|)
      (μ.prod μ) :=
    ((integrable_code hm hg).sub (integrable_code hm
      (g := fun j x => a j x / μ.real (cell f j)) (fun j => (hi j).div_const _))).abs
  have he : ∀ᵐ x ∂μ, ∀ j, (∫ y in cell f j, K (x,y) ∂μ) =
      (μ[flag (cell f j) | mA]) x :=
    ae_all_iff.mpr fun j => section_cond ha hb h (hd j)
  have hsum : (∫ x, ∑ j, V j x ∂μ) ≤ n * η := by
    rw [integral_finsetSum _ (fun j _ => hv j)]
    refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => η)
      (fun j _ => hp _ (hd j))).trans ?_
    simp
  rw [integral_prod _ hs,integral_prod _ ht]
  refine le_trans ?_ (add_le_add le_rfl hsum)
  have hw : Integrable (fun x => ∑ j, V j x) μ :=
    integrable_finsetSum _ fun j _ => hv j
  rw [← integral_add ht.integral_prod_left hw]
  refine integral_mono_ae hs.integral_prod_left (ht.integral_prod_left.add hw) ?_
  filter_upwards [h.integrable.prod_right_ae,ht.prod_right_ae,he] with x hx hz heq
  have hx' := letter_sum hm (fun j => g j x) (fun j => a j x) hx hz
  simp_rw [heq] at hx'
  exact hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
