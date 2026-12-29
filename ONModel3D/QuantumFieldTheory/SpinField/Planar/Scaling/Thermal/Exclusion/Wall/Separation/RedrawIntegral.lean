module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Interior

/-! Integral factorization for signed insertions of arbitrary
lattice size follows from the exact angular resampling law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory StatisticalMechanics
variable {A D H : Set Site} {X Y : Reading}

theorem Resets.law (hr : Resets A H) : replaced A H = vacuum := by
  refine Measure.ext fun E hE => ?_
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  rw [← integral_indicator_one hE,← integral_indicator_one hE]
  exact (integral_resample vacuum A H (hv.mask hE)).trans (hr _ (hv.mask hE)).symm

theorem Resets.pair (hr : Resets A H) (hd : D ∩ A ⊆ H)
    (hx : Measurable X) (hy : Measurable Y) (ha : DependsOn X A) (hb : DependsOn Y D)
    (hi : Integrable (X * Y) vacuum) :
    (∫ σ, X σ * Y σ ∂vacuum) = ∫ σ, X σ * predictOld H Y σ ∂vacuum := by
  have hu : Integrable (fun z => X z.1 * Y z.2) (jointDraw H) := by
    rw [← hr.law] at hi
    refine (hi.comp_measurable (paste_measurable A)).congr ?_
    exact (pasted_right hd hb).mono fun z hz => congrArg₂ (· * ·) (paste_left A ha z) hz
  conv_lhs => rw [← hr.law,replaced,integral_map (paste_measurable A).aemeasurable
    (hx.fun_mul hy).aestronglyMeasurable]
  refine (integral_congr_ae ((pasted_right hd hb).mono fun z hz =>
    congrArg₂ (· * ·) (paste_left A ha z) hz)).trans ?_
  refine (Measure.integral_compProd hu).trans ?_
  exact integral_congr_ae (.of_forall fun σ => integral_const_mul (μ := redraw H σ) (X σ) Y)

theorem Resets.finite (A : Finset Site) : Resets A (rim A) :=
  fun _ hx => (vacuum_exterior A hx).symm

theorem Resets.reverse (hr : Resets A H) (hd : D ∩ A ⊆ H)
    (hu : ∀ x, x ∈ D ∨ x ∈ A) : Resets D H := by
  refine Resets.of_products hu fun X Y hx hy he hf => ?_
  have ht := hr.pair hd hy.1 hx.1 hf he ((hy.mul hx).int vacuum)
  have ha := inner_predict hy (predictOld_valid H hx) (predictOld_on ..)
  have hb := inner_predict hx (predictOld_valid H hy) (predictOld_on ..)
  simp_rw [mul_comm (Y _)] at ht ha
  simp_rw [mul_comm (predictOld H Y _)] at ha
  exact ht.trans (ha.symm.trans hb)

theorem Resets.complement (hr : Resets A H) : Resets Aᶜ H :=
  hr.reverse (fun _ h => False.elim (h.1 h.2)) (fun _ => or_iff_not_imp_left.mpr
    fun h => of_not_not h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
