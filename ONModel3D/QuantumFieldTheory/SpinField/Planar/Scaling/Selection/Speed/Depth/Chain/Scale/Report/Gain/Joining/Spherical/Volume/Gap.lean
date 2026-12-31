module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball

/-! Scale-gap volume of a finite labelled diagram, in chord distance and with a fixed upper scale. Repeated labels are harmless because the union is taken before computing the area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


def cover (p : ι → Space) (a : ι → ℝ) (r : ℝ) : Set Space :=
  ⋃ i, {z | a i ≤ r ∧ z ∈ ball (p i) r}

def mass (p : ι → Space) (a : ι → ℝ) (r : ℝ) := area.real (cover p a r)

def density (p : ι → Space) (a : ι → ℝ) (r : ℝ) := mass p a r / r^4

def total (p : ι → Space) (a : ι → ℝ) (D : ℝ) := ∫ r in Ioc 0 D, density p a r

omit [Fintype ι] in
theorem nonneg (p : ι → Space) (a : ι → ℝ) (D : ℝ) : 0 ≤ total p a D :=
  integral_nonneg fun _ => div_nonneg measureReal_nonneg (by positivity)

omit [Fintype ι] in
theorem cover_mono (p : ι → Space) (a : ι → ℝ) : Monotone (cover p a) := by
  intro r s h z hz
  obtain ⟨i,ha,hz⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,ha.trans h,ball_subset_ball h hz⟩

theorem cover_measurable (p : ι → Space) (a : ι → ℝ) (r : ℝ) :
    MeasurableSet (cover p a r) :=
  MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter measurableSet_ball

omit [Fintype ι] in
theorem mass_mono (p : ι → Space) (a : ι → ℝ) : Monotone (mass p a) :=
  fun _ _ h => measureReal_mono (cover_mono p a h)

theorem integrable (ha : ∀ i, 0 < a i) (p : ι → Space) (D : ℝ) :
    IntegrableOn (density p a) (Ioc 0 D) := by
  classical
  let A := insert (1:ℝ) (Finset.univ.image a)
  have hA : A.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let b := A.min' hA
  have hb : 0 < b := by
    rcases Finset.mem_insert.mp (Finset.min'_mem A hA) with h|h
    · exact one_pos.trans_eq h.symm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (ha i).trans_eq hi
  have hl (i) : b ≤ a i :=
    Finset.min'_le A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hm : Measurable (density p a) := (mass_mono p a).measurable.div (measurable_id.pow_const 4)
  refine Measure.integrableOn_of_bounded (M := mass p a D / b^4) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [density,Real.norm_of_nonneg (div_nonneg (show 0 ≤ mass p a r from measureReal_nonneg) (by positivity : 0 ≤ r^4))]
  rcases le_or_gt b r with h|h
  · exact div_le_div₀ measureReal_nonneg (mass_mono p a hr.2) (pow_pos hb _)
      (pow_le_pow_left₀ hb.le h _)
  have he : cover p a r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
    exact h.not_ge ((hl i).trans hi)
  rw [mass,he,measureReal_empty,zero_div]
  exact div_nonneg measureReal_nonneg (by positivity)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
