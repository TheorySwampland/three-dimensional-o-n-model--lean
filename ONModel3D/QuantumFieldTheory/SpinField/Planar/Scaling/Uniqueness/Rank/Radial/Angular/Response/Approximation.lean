module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Schwarz

/-! # Passage to square-integrable tests

A uniform bound for the readings controls the approximation error
independently of the mesh index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} {l : Filter ι} {F W : ι → X → ℝ} {f w : X → ℝ} {M : ℝ}

private theorem compare {u v : X → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    (hv : MemLp v 2 μ) (h : cost μ u ≤ M) :
    dist (∫ x, u x * w x ∂μ) (∫ x, u x * v x ∂μ) ≤
      Real.sqrt (M * cost μ (fun x => w x - v x)) := by
  have hi : Integrable (fun x => u x * w x) μ := hu.integrable_mul hw
  have hj : Integrable (fun x => u x * v x) μ := hu.integrable_mul hv
  rw [Real.dist_eq, ← integral_sub hi hj]
  simp only [← mul_sub]
  exact Real.le_sqrt_of_sq_le ((schwarz_integral hu (hw.sub hv)).trans
    (mul_le_mul_of_nonneg_right h (cost_nonneg _ _)))

theorem approximation (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (hw : MemLp w 2 μ) (h : Integrable (fun x => f x * w x) μ)
    (v : ℕ → X → ℝ) (hv : ∀ n, MemLp (v n) 2 μ)
    (ht : ∀ n, Tested l μ F f (v n))
    (hs : Tendsto (fun n => cost μ (fun x => w x - v n x)) atTop (𝓝 0))
    (hu : Tendsto (fun n => ∫ x, f x * v n x ∂μ) atTop (𝓝 (∫ x, f x * w x ∂μ))) :
    Tested l μ F f w := by
  refine ⟨h, hF.mono fun _ hi => hi.1.integrable_mul hw, ?_⟩
  have hc : Tendsto (fun n => Real.sqrt (M * cost μ (fun x => w x - v n x))) atTop
      (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using (hs.const_mul M).sqrt
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn'⟩ := ((hc.eventually_lt_const he).and
    (Metric.tendsto_nhds.mp hu _ he)).exists
  filter_upwards [hF, Metric.tendsto_nhds.mp (ht n).limit _ he] with i hi hj
  exact (dist_triangle4 _ (∫ x, F i x * v n x ∂μ) (∫ x, f x * v n x ∂μ) _).trans_lt
    ((add_lt_add (add_lt_add ((compare hi.1 hw (hv n) hi.2).trans_lt hn) hj) hn').trans_eq
      (by ring))

theorem variable_weight (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (hw : MemLp w 2 μ) (ht : Tested l μ F f w)
    (hm : ∀ᶠ i in l, MemLp (W i) 2 μ)
    (hs : Tendsto (fun i => cost μ (fun x => W i x - w x)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x * W i x ∂μ) l (𝓝 (∫ x, f x * w x ∂μ)) := by
  have hd := vanish (v := fun i x => W i x - w x) hF (hm.mono fun _ hi => hi.sub hw) hs
  have ht' := hd.add ht.limit
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [hF, hm] with i hi hj
  have hk : Integrable (fun x => F i x * W i x) μ := hi.1.integrable_mul hj
  have hiw : Integrable (fun x => F i x * w x) μ := hi.1.integrable_mul hw
  simp only [mul_sub, integral_sub hk hiw, sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
end
