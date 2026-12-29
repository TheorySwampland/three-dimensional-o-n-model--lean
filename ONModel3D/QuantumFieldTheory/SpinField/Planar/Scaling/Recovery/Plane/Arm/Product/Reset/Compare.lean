module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Rectangle

/-! The two orders of resampling have the same strictly positive density.
Rectangular tests therefore separate the remaining multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

namespace Table

variable (D : Table C A B)

theorem weight_ne (z : Pair C A B) : D.weight z ≠ 0 := by
  unfold weight
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (D.r_pos _ _).ne')
    (Complex.ofReal_ne_zero.mpr (D.r_pos _ _).ne'))
    (Complex.ofReal_ne_zero.mpr (D.s_pos _ _).ne'))
    (Complex.ofReal_ne_zero.mpr (D.s_pos _ _).ne')

private theorem weighted_integrable {f : Pair C A B → ℂ}
    (hf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) :
    Integrable (fun z => D.weight z * f z) D.pairs := by
  refine Integrable.of_bound (D.weight_measurable.mul hf).aestronglyMeasurable 1
    (.of_forall fun z => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.weight_le z)).trans (bf z)

theorem compare {f g : Pair C A B → ℂ}
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1)
    (h : ∀ u v : Set (C × A × B), MeasurableSet u → MeasurableSet v →
      (∫ z in rect u v, D.weight z * f z ∂D.pairs) =
        ∫ z in rect u v, D.weight z * g z ∂D.pairs) :
    f =ᵐ[D.pairs] g := by
  have hf' := D.weighted_integrable hf bf
  have hg' := D.weighted_integrable hg bg
  let join (w : (C × A × B) × (C × A × B)) : Pair C A B := (w.1.1,w.1.2,w.2.2)
  have hm : Measurable join :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  have ht := rectangle_zero_of_map (hf'.sub hg') ends join ends_measurable hm
    (fun _ => rfl) (fun u hu v hv => by
      simp only [Pi.sub_apply]
      rw [integral_sub hf'.integrableOn hg'.integrableOn]
      exact sub_eq_zero.mpr (h u v hu hv))
  filter_upwards [ht] with z hz
  exact mul_left_cancel₀ (D.weight_ne z) (sub_eq_zero.mp hz)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
