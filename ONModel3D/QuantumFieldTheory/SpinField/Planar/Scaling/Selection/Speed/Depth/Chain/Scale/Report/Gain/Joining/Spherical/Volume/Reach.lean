module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Layer

/-! The capped inverse cube of the nearest label is paid by the spherical gap integral and a constant times the total surface area. -/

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


def reach (p : ι → Space) (a : ι → ℝ) (y : Space) :=
  ⨅ i, max (dist y (p i)) (a i)

theorem reach_measurable : Measurable (reach p a) :=
  Measurable.iInf fun _ => (measurable_id.dist measurable_const).max measurable_const

variable [Nonempty ι]

theorem reach_attained (p : ι → Space) (a : ι → ℝ) (y : Space) :
    ∃ i, reach p a y = max (dist y (p i)) (a i) := by
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i => max (dist y (p i)) (a i))
  exact ⟨i,hi.symm⟩

theorem reach_pos (ha : ∀ i, 0 < a i) (p : ι → Space) (y : Space) :
    0 < reach p a y := by
  obtain ⟨i,hi⟩ := reach_attained p a y
  exact ((ha i).trans_le (le_max_right _ _)).trans_eq hi.symm

theorem reach_cover (p : ι → Space) (a : ι → ℝ) (r : ℝ) :
    {y | reach p a y < r} ⊆ cover p a r := by
  intro y hy
  obtain ⟨i,hi⟩ := reach_attained p a y
  have h := max_lt_iff.mp (hi.symm.trans_lt hy)
  exact mem_iUnion.mpr ⟨i,h.2.le,h.1⟩

theorem above_bound (ha : ∀ i, 0 < a i) (p : ι → Space) (D : ℝ) :
    (∫⁻ y, above D (reach p a y) ∂area) ≤ ENNReal.ofReal (3*total p a D) := by
  rw [layers area reach_measurable,total,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((integrable ha p D).const_mul 3)
      (.of_forall fun r => mul_nonneg zero_le_three (div_nonneg measureReal_nonneg (by positivity)))]
  refine lintegral_mono fun r => ?_
  refine (mul_le_mul_right (measure_mono (reach_cover p a r)) (kernel r)).trans_eq ?_
  rw [← ofReal_measureReal (measure_ne_top area _),kernel,← ENNReal.ofReal_mul (by positivity)]
  unfold density mass
  congr 1
  ring

theorem reach_bound (ha : ∀ i, 0 < a i) (p : ι → Space) (hD : 0 < D) :
    (∫⁻ y, ENNReal.ofReal (((min D (reach p a y))^3)⁻¹) ∂area) ≤
      ENNReal.ofReal ((D^3)⁻¹ * area.real univ + 3*total p a D) := by
  simp only [fun y => clipped (D := D) (reach_pos ha p y)]
  rw [lintegral_add_left measurable_const,lintegral_const,
    ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg)
      (mul_nonneg zero_le_three (nonneg ..)),ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal (measure_ne_top _ _)]
  exact add_le_add le_rfl (above_bound ha p D)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
