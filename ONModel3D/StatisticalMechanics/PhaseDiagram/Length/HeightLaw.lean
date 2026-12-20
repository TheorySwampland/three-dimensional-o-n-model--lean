module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Align
import ONModel3D.StatisticalMechanics.BondTransform

/-! The coordinate law of the sphere in continuity/sphere.md, lines 76–82.
For two distinct axes every height in `[-1, 1]` is attained, so
the spherical prior gives positive mass to each open subinterval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

variable {N : ℕ+}

def heightLaw (i : Fin N) : Measure ℝ :=
  (sphereLaw N).map (fun s => s.val i)

instance (i : Fin N) : IsProbabilityMeasure (heightLaw i) := by
  unfold heightLaw
  infer_instance

theorem ae_heightLaw (i : Fin N) : ∀ᵐ x ∂heightLaw i, x ∈ Set.Icc (-1 : ℝ) 1 := by
  refine (ae_map_iff (spinCoordinate N i).measurable.aemeasurable measurableSet_Icc).mpr ?_
  refine ae_of_all _ fun s => abs_le.mp ?_
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le s.val i).trans_eq (norm_eq_of_mem_sphere s)

theorem heightLaw_pos {i j : Fin N} (hij : i ≠ j) (a b : ℝ) (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : 0 < heightLaw i (Set.Ioo a b) := by
  have hc : Continuous (fun s : Spin N => s.val i) := (spinCoordinate N i).continuous
  rw [heightLaw,Measure.map_apply hc.measurable measurableSet_Ioo]
  apply (isOpen_Ioo.preimage hc).measure_pos (sphereLaw N)
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  have hx : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hax.le,hxb.le.trans hb⟩
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  obtain ⟨U,hu,_⟩ := exists_align hij.symm s.val (abs_nonneg x)
    (hx.trans_eq (norm_eq_of_mem_sphere s).symm)
  have hn : ‖U s.val‖ = 1 := (U.norm_map _).trans (norm_eq_of_mem_sphere s)
  rcases le_total 0 x with hp | hn'
  · refine ⟨⟨U s.val,by rw [Metric.mem_sphere,dist_zero_right,hn]⟩,?_⟩
    change U s.val i ∈ Set.Ioo a b
    rw [hu,abs_of_nonneg hp]
    exact ⟨hax,hxb⟩
  · refine ⟨⟨-U s.val,by rw [Metric.mem_sphere,dist_zero_right,norm_neg,hn]⟩,?_⟩
    change -(U s.val i) ∈ Set.Ioo a b
    rw [hu,abs_of_nonpos hn',neg_neg]
    exact ⟨hax,hxb⟩

theorem integral_heightLaw (i : Fin N) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂heightLaw i) = ∫ s, f (s.val i) ∂sphereLaw N :=
  integral_map (spinCoordinate N i).measurable.aemeasurable hf.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
