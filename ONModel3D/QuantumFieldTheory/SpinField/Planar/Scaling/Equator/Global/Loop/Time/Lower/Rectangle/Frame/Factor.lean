module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Anchor
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Probability.Kernel.Composition.Prod

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
  [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]

/-- A measurable rank-one circle-valued function on a product of two Markov kernels
admits measurable phases on the two factors. -/
theorem rank_one (μ : Measure C) [SFinite μ] (P : Kernel C A) (Q : Kernel C B)
    [IsMarkovKernel P] [IsMarkovKernel Q] {u : C × A × B → Circle} (hu : Measurable u)
    (h : ∀ᵐ c ∂μ, ∀ᵐ a ∂P c, ∀ᵐ a' ∂P c, ∀ᵐ b ∂Q c, ∀ᵐ b' ∂Q c,
      u (c, a, b) * (u (c, a', b))⁻¹ = u (c, a, b') * (u (c, a', b'))⁻¹) :
    ∃ (v : C × A → Circle) (w : C × B → Circle), Measurable v ∧ Measurable w ∧
      ∀ᵐ c ∂μ, ∀ᵐ a ∂P c, ∀ᵐ b ∂Q c, u (c, a, b) = v (c, a) * w (c, b) := by
  have huc := Circle.measurable_coe.comp hu
  let R : Set (C × (A × B) × (A × B)) := {x |
    u (x.1, x.2.1.1, x.2.1.2) * (u (x.1, x.2.2.1, x.2.1.2))⁻¹ =
      u (x.1, x.2.1.1, x.2.2.2) * (u (x.1, x.2.2.1, x.2.2.2))⁻¹}
  have hR : MeasurableSet R := by
    dsimp only [R]
    simp_rw [← Circle.coe_inj, Circle.coe_mul, Circle.coe_inv]
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hrect : ∀ᵐ c ∂μ, ∀ᵐ x ∂(P ×ₖ Q) c, ∀ᵐ y ∂(P ×ₖ Q) c, (c, x, y) ∈ R := by
    filter_upwards [h] with c hc
    simp only [Kernel.prod_apply]
    have hfixed : MeasurableSet {z : (A × B) × (A × B) | (c, z.1, z.2) ∈ R} :=
      hR.preimage (measurable_const.prodMk measurable_id)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_ae_measure _ hfixed)).2
    filter_upwards [hc] with a ha
    have hraw : MeasurableSet {z : (A × B) × B | (c, (a, z.1.2), (z.1.1, z.2)) ∈ R} :=
      hR.preimage (by fun_prop)
    have hswap := (Measure.ae_ae_comm (measurableSet_ae_measure (Q c) hraw)).1 ha
    filter_upwards [hswap] with b hb
    exact (Measure.ae_prod_iff_ae_ae (hR.preimage (by fun_prop))).2 hb
  obtain ⟨f, hf, hanchor⟩ := exists_anchor μ (P ×ₖ Q) (P ×ₖ Q) hR hrect
  let v (x : C × A) : Circle :=
    u (x.1, x.2, (f x.1).2) * (u (x.1, (f x.1).1, (f x.1).2))⁻¹
  let w (x : C × B) : Circle := u (x.1, (f x.1).1, x.2)
  have hv : Measurable v := by
    apply Circle.measurable_iff.2
    simp only [v, Circle.coe_mul, Circle.coe_inv]
    fun_prop
  have hw : Measurable w := hu.comp (by fun_prop)
  refine ⟨v, w, hv, hw, ?_⟩
  filter_upwards [hanchor] with c hc
  rw [Kernel.prod_apply] at hc
  have hsection : MeasurableSet {x : A × B | (c, x, f c) ∈ R} :=
    hR.preimage (by fun_prop)
  filter_upwards [(Measure.ae_prod_iff_ae_ae hsection).1 hc] with a ha
  filter_upwards [ha] with b hb
  exact mul_inv_eq_iff_eq_mul.mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
